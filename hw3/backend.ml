(* ll ir compilation -------------------------------------------------------- *)

open Ll
open X86

(* Overview ----------------------------------------------------------------- *)

(* We suggest that you spend some time understanding this entire file and
   how it fits with the compiler pipeline before making changes.  The suggested
   plan for implementing the compiler is provided on the project web page.
*)


(* helpers ------------------------------------------------------------------ *)

(* Map LL comparison operations to X86 condition codes *)
let compile_cnd = function
  | Ll.Eq  -> X86.Eq
  | Ll.Ne  -> X86.Neq
  | Ll.Slt -> X86.Lt
  | Ll.Sle -> X86.Le
  | Ll.Sgt -> X86.Gt
  | Ll.Sge -> X86.Ge



(* locals and layout -------------------------------------------------------- *)

(* One key problem in compiling the LLVM IR is how to map its local
   identifiers to X86 abstractions.  For the best performance, one
   would want to use an X86 register for each LLVM %uid.  However,
   since there are an unlimited number of %uids and only 16 registers,
   doing so effectively is quite difficult.  We will see later in the
   course how _register allocation_ algorithms can do a good job at
   this.

   A simpler, but less performant, implementation is to map each %uid
   in the LLVM source to a _stack slot_ (i.e. a region of memory in
   the stack).  Since LLVMlite, unlike real LLVM, permits %uid locals
   to store only 64-bit data, each stack slot is an 8-byte value.

   [ NOTE: For compiling LLVMlite, even i1 data values should be represented
   in 64 bit. This greatly simplifies code generation. ]

   We call the datastructure that maps each %uid to its stack slot a
   'stack layout'.  A stack layout maps a uid to an X86 operand for
   accessing its contents.  For this compilation strategy, the operand
   is always an offset from %rbp (in bytes) that represents a storage slot in
   the stack.
*)

type layout = (uid * X86.operand) list

(* A context contains the global type declarations (needed for getelementptr
   calculations) and a stack layout. *)
type ctxt = { tdecls : (tid * ty) list
            ; layout : layout
            }

(* useful for looking up items in tdecls or layouts *)
let lookup m x = List.assoc x m


(* compiling operands  ------------------------------------------------------ *)

(* LLVM IR instructions support several kinds of operands.

   LL local %uids live in stack slots, whereas global ids live at
   global addresses that must be computed from a label.  Constants are
   immediately available, and the operand Null is the 64-bit 0 value.

     NOTE: two important facts about global identifiers:

     (1) You should use (Platform.mangle gid) to obtain a string
     suitable for naming a global label on your platform (OS X expects
     "_main" while linux expects "main").

     (2) 64-bit assembly labels are not allowed as immediate operands.
     That is, the X86 code: movq _gid %rax which looks like it should
     put the address denoted by _gid into %rax is not allowed.
     Instead, you need to compute an %rip-relative address using the
     leaq instruction:   leaq _gid(%rip).

   One strategy for compiling instruction operands is to use a
   designated register (or registers) for holding the values being
   manipulated by the LLVM IR instruction. You might find it useful to
   implement the following helper function, whose job is to generate
   the X86 instruction that moves an LLVM operand into a designated
   destination (usually a register).
*)
let compile_operand (ctxt:ctxt) (dest:X86.operand) : Ll.operand -> ins =
  function
    Ll.Null ->  (Movq, [Imm (Lit 0L); dest])
    | Ll.Const c -> (Movq, [Imm (Lit c); dest])
    | Ll.Gid gid ->
      (Leaq, [Ind3 (Lbl (Platform.mangle gid), Rip); dest])
    | Ll.Id uid ->
      let src = lookup ctxt.layout uid in
      (Movq, [src; dest])


(* compiling call  ---------------------------------------------------------- *)

(* You will probably find it helpful to implement a helper function that
   generates code for the LLVM IR call instruction.

   The code you generate should follow the x64 System V AMD64 ABI
   calling conventions, which places the first six 64-bit (or smaller)
   values in registers and pushes the rest onto the stack.  Note that,
   since all LLVM IR operands are 64-bit values, the first six
   operands will always be placed in registers.  (See the notes about
   compiling fdecl below.)

   [ NOTE: It is the caller's responsibility to clean up arguments
   pushed onto the stack, so you must free the stack space after the
   call returns. ]

   [ NOTE: Don't forget to preserve caller-save registers (only if
   needed). ]
*)




(* compiling getelementptr (gep)  ------------------------------------------- *)

(* The getelementptr instruction computes an address by indexing into
   a datastructure, following a path of offsets.  It computes the
   address based on the size of the data, which is dictated by the
   data's type.

   To compile getelementptr, you must generate x86 code that performs
   the appropriate arithmetic calculations.
*)

(* [size_ty] maps an LLVMlite type to a size in bytes.
    (needed for getelementptr)

   - the size of a struct is the sum of the sizes of each component
   - the size of an array of t's with n elements is n * the size of t
   - all pointers, I1, and I64 are 8 bytes
   - the size of a named type is the size of its definition

   - Void, i8, and functions have undefined sizes according to LLVMlite.
     Your function should simply return 0 in those cases
*)
let rec size_ty (tdecls:(tid * ty) list) (t:Ll.ty) : int =
  match t with
  | Ll.Ptr _ -> 8
  | Ll.I1 -> 8
  | Ll.I64 -> 8
  | Ll.Struct fields ->
    List.fold_left (fun acc f -> acc + (size_ty tdecls f)) 0 fields
  | Ll.Array (n, et) ->
    n * (size_ty tdecls et)
  | Ll.Namedt id ->
    let def = lookup tdecls id in
    size_ty tdecls def
  | Ll.Void | Ll.I8 | Ll.Fun _ -> 0


(* Generates code that computes a pointer value.

   1. op must be of pointer type: t*

   2. the value of op is the base address of the calculation

   3. the first index in the path is treated as the index into an array
     of elements of type t located at the base address

   4. subsequent indices are interpreted according to the type t:

     - if t is a struct, the index must be a constant n and it
       picks out the n'th element of the struct. [ NOTE: the offset
       within the struct of the n'th element is determined by the
       sizes of the types of the previous elements ]

     - if t is an array, the index can be any operand, and its
       value determines the offset within the array.

     - if t is any other type, the path is invalid

   5. if the index is valid, the remainder of the path is computed as
      in (4), but relative to the type f the sub-element picked out
      by the path so far
*)
(* helper func for compile_gep*)
let is_aggregate_ty = function
  | Ll.Struct _ | Ll.Array _ -> true
  | _ -> false

let compile_gep (ctxt:ctxt) (uid:uid) (op : Ll.ty * Ll.operand) (path: Ll.operand list) : ins list =
  let (base_ty, base_op) = op in

  (*first operand must be pointer type *)
  let element_ty = match base_ty with
    | Ll.Ptr inner -> inner
    | _ -> failwith "compile_gep: base must be a pointer type"
  in

  (* GEP must have least one index *)
  if path = [] then failwith "compile_gep: empty index list";

  (*regs: %rax = base pointer, %r10 = temp index, %r11 = temp for immed/mul *)
  let base_reg = Reg Rax in
  let idx_reg = Reg R10 in
  let tmp_reg = Reg R11 in

  (* load base pointer*)
  let init_base = compile_operand ctxt base_reg base_op in
  (*base reg contains base offset*)

  let rec sum_struct_offsets tdecls fields n =
    let rec aux i acc =
      if i >= n then acc
      else aux (i+1) (acc + (size_ty tdecls (List.nth fields i)))
    in aux 0 0
  in

  (* go through indices calc offsets *)
  let rec walk curr_ty is_first path acc =
    match path with
    | [] -> acc
    | idx :: rest ->
      if is_first then
        (*first index scales by pointed-to element size*)
        let elem_size = size_ty ctxt.tdecls curr_ty in
        let mov_idx = compile_operand ctxt idx_reg idx in
        let scale_ins =
          if elem_size = 0 then []
          else if elem_size = 1 then 
            [mov_idx; (Addq, [idx_reg; base_reg])]
          else
            [mov_idx;
             (Movq, [Imm (Lit (Int64.of_int elem_size)); tmp_reg]);
             (Imulq, [tmp_reg; idx_reg]); 
             (Addq, [idx_reg; base_reg])]
        in
        (* after first index, continue with original element type *)
        walk curr_ty false rest (acc @ scale_ins)
      else
        (*subsequent indices - must be constants unless array*)
        let rec resolve_type =
          function | Ll.Namedt id ->
            let def = lookup ctxt.tdecls id in
            resolve_type def
          | other -> other in
        let curr_res_ty = resolve_type curr_ty in
        match curr_res_ty with
        | Ll.Array (_, elem_ty) ->
          let elem_size = size_ty ctxt.tdecls elem_ty in
          let mov_idx = compile_operand ctxt idx_reg idx in
          let scale_ins =
            if elem_size = 0 then []
            else if elem_size = 1 then
              [mov_idx; (Addq, [idx_reg; base_reg])]
            else
              [mov_idx;
               (Movq, [Imm (Lit (Int64.of_int elem_size)); tmp_reg]);
               (Imulq, [tmp_reg; idx_reg]);
               (Addq, [idx_reg; base_reg])]
          in
          walk elem_ty false rest (acc @ scale_ins)
          
        | Ll.Struct fields ->
          (* must be constant for struct indexing *)
          begin match idx with
          | Ll.Const n ->
            let n_int = Int64.to_int n in
            if n_int < 0 || n_int >= List.length fields then
              (* out of bounds -> result is undefined *)
              (print_endline "compile_gep: struct index out of bounds";
              [(Movq, [Imm (Lit 0L); base_reg])])
            else
              let offset = sum_struct_offsets ctxt.tdecls fields n_int in
              let instr = (Addq, [Imm (Lit (Int64.of_int offset)); base_reg]) in
              let next_ty = List.nth fields n_int in
              walk next_ty false rest (acc @ [instr])
          | _ -> failwith "compile_gep: struct index must be constant"
          end
            
        | _ -> 
          if is_aggregate_ty curr_ty then
            (* invalid path into aggregate *)
            (print_endline "compile_gep: invalid path into aggregate type";
            [(Movq, [Imm (Lit 0L); base_reg])])
          else
            (*non-aggregate type with remaining indices -> undefined *)
            ( print_endline "compile_gep: invalid path into non-aggregate type";
            (* print current state:*)
            print_endline ("current type: " ^ (match curr_ty with
              | Ll.Struct _ -> "Struct"
              | Ll.Array _ -> "Array"
              | Ll.Namedt tid -> "namedt: " ^ tid
              | _ -> "other"));
              [(Movq, [Imm (Lit 0L); base_reg])])
  in

  let body_instrs = walk element_ty true path [] in

  (* store final pointer *)
  let dest_loc = lookup ctxt.layout uid in
  let store_res = (Movq, [base_reg; dest_loc]) in
  
  init_base :: (body_instrs @ [store_res])

(* compiling instructions  -------------------------------------------------- *)

(* This helper function computes the location of the nth incoming
   function argument: either in a register or relative to %rbp,
   according to the calling conventions.  You might find it useful for
   compile_fdecl.

   [ NOTE: the first six arguments are numbered 0 .. 5 ]
*)
let arg_loc (n : int) : operand =
  match n with
    | x when x < 0 -> failwith "arg_loc: negative argument number"
    | 0 -> Reg Rdi
    | 1 -> Reg Rsi
    | 2 -> Reg Rdx
    | 3 -> Reg Rcx
    | 4 -> Reg R08
    | 5 -> Reg R09
    | _ -> Ind3 (Lit (Int64.of_int ((n - 4) * 8)), Rbp)


(* The result of compiling a single LLVM instruction might be many x86
   instructions.  We have not determined the structure of this code
   for you. Some of the instructions require only a couple of assembly
   instructions, while others require more.  We have suggested that
   you need at least compile_operand, compile_call, and compile_gep
   helpers; you may introduce more as you see fit.

   Here are a few notes:

   - Icmp:  the Setb instruction may be of use.  Depending on how you
     compile Cbr, you may want to ensure that the value produced by
     Icmp is exactly 0 or 1.

   - Load & Store: these need to dereference the pointers. Const and
     Null operands aren't valid pointers.  Don't forget to
     Platform.mangle the global identifier.

   - Alloca: needs to return a pointer into the stack

   - Bitcast: does nothing interesting at the assembly level
*)
let compile_insn (ctxt:ctxt) ((uid:uid), (i:Ll.insn)) : X86.ins list =
  match i with
    Ll.Binop (op, _, lhs, rhs) ->
      let lhs_reg = Reg Rax in
      let rhs_reg = Reg Rcx in
      let mov_lhs = compile_operand ctxt lhs_reg lhs in
      let mov_rhs = compile_operand ctxt rhs_reg rhs in
      let binop_ins =
        match op with
          Ll.Add -> (Addq, [rhs_reg; lhs_reg])
        | Ll.Sub -> (Subq, [rhs_reg; lhs_reg])
        | Ll.Mul -> (Imulq, [rhs_reg; lhs_reg])
        | Ll.Shl -> (Shlq, [rhs_reg; lhs_reg])
        | Ll.Lshr -> (Shrq, [rhs_reg; lhs_reg])
        | Ll.Ashr -> (Sarq, [rhs_reg; lhs_reg])
        | Ll.And -> (Andq, [rhs_reg; lhs_reg])
        | Ll.Or  -> (Orq, [rhs_reg; lhs_reg])
        | Ll.Xor -> (Xorq, [rhs_reg; lhs_reg]) in
      let dest_reg =
        lhs_reg in
      let mov_res = 
        let dest_loc = lookup ctxt.layout uid in
        (Movq, [dest_reg; dest_loc])
      in
      [mov_lhs; mov_rhs; binop_ins; mov_res]
    | Ll.Icmp (cnd, _, lhs, rhs) ->
      let lhs_reg = Reg Rax in
      let rhs_reg = Reg Rbx in
      let dest_loc = lookup ctxt.layout uid in
      let reset_dest = (Movq, [Imm (Lit 0L); dest_loc]) in
      let mov_lhs = compile_operand ctxt lhs_reg lhs in
      let mov_rhs = compile_operand ctxt rhs_reg rhs in
      let cmp_ins = (Cmpq, [rhs_reg; lhs_reg]) in
      let set_ins = (Set (compile_cnd cnd), [dest_loc]) in
      [mov_lhs; mov_rhs; reset_dest; cmp_ins; set_ins]
    | Ll.Alloca _ -> (*since we only do 64-bit, type doesn't matter *)
      let stack_alloc = (Pushq, [Imm (Lit 0L)]) in
      let mov_res = 
        let dest_loc = lookup ctxt.layout uid in
        (Movq, [Reg Rsp; dest_loc])
      in
      [(Pushq, [Imm (Lit 0L)]); stack_alloc; mov_res] (* push another time just for stack alignment*)
    | Ll.Load (_, ptr_op) ->
      let dest_loc = lookup ctxt.layout uid in (*ptr offset potentially*)
      let ptr_reg = Rax in
      let dest_reg = Rbx in
      let ptr_to_reg = compile_operand ctxt (Reg ptr_reg) ptr_op in
      let load_ins = (Movq, [Ind2 ptr_reg; Reg dest_reg]) in
      let store_res = (Movq, [Reg dest_reg; dest_loc]) in
      [ptr_to_reg; load_ins; store_res]
    | Ll.Store (_, src_op, ptr_op) ->
      let src_reg = Reg Rax in
      let ptr_reg = Rbx in
      let src_mov = compile_operand ctxt (src_reg) src_op in
      let ptr_mov = compile_operand ctxt (Reg ptr_reg) ptr_op in
      (*src_reg holds value of src_op, ptr_reg hold value of type ptr_op/*src_op*)
      let store_ins = (Movq, [src_reg; Ind2 ptr_reg]) in
      [src_mov; ptr_mov; store_ins]
    | Ll.Call (_, fn_op, arg_ops) ->
      let ret_reg = Reg Rax in
      let arg_movs = List.mapi (fun i (_, arg) ->
        let buffer_reg = Reg R10 in
        let mov_to_buf : ins = compile_operand ctxt buffer_reg arg in
        let buf_to_arg = if i < 6 then
          let arg_reg = arg_loc i in
          (Movq, [buffer_reg; arg_reg])
        else
          (Pushq, [buffer_reg]) in
        [mov_to_buf; buf_to_arg]
      ) arg_ops in
      let arg_func = Reg R10 in
      let fn_mov = compile_operand ctxt arg_func fn_op in
      let call_ins = (Callq, [arg_func]) in
      let store_ins = 
        let dest_loc = lookup ctxt.layout uid in
        (Movq, [ret_reg; dest_loc]) in
      let args_align = 
        if (List.length arg_ops) > 6 && ((List.length arg_ops - 6) mod 2) = 1 then
          [(Subq, [Imm (Lit 8L); Reg Rsp])]
        else []  
      in
      let cleanup = 
        if List.length arg_ops > 6 then
          let n_pops = List.length arg_ops - 6 + (List.length args_align) in
          [(Addq, [Imm (Lit (Int64.of_int (n_pops * 8))); Reg Rsp])]
        else []  
      in
      (*move args in reverse order since register named doesn't matter, and stack should be reversed*)
      args_align @ (List.flatten (List.rev arg_movs) ) @ [fn_mov; call_ins; store_ins] @ cleanup
    | Ll.Bitcast (_, src, _) ->
      let dest_loc = lookup ctxt.layout uid in
      let tmp_reg = Reg Rax in
      let mov_src = compile_operand ctxt tmp_reg src in
      let store_res = (Movq, [tmp_reg; dest_loc]) in
      [mov_src; store_res]
    | Ll.Gep(ty, op, opList) -> compile_gep ctxt uid (ty, op) opList



(* compiling terminators  --------------------------------------------------- *)

(* prefix the function name [fn] to a label to ensure that the X86 labels are
   globally unique . *)
let mk_lbl (fn:string) (l:string) = fn ^ "." ^ l

(* Compile block terminators is not too difficult:

   - Ret should properly exit the function: freeing stack space,
     restoring the value of %rbp, and putting the return value (if
     any) in %rax.

   - Br should jump

   - Cbr branch should treat its operand as a boolean conditional

   [fn] - the name of the function containing this terminator
*)
let compile_terminator (fn:string) (ctxt:ctxt) (t:Ll.terminator) : ins list =
  match t with
    Ll.Br lbl ->
      [ (Jmp, [Imm (Lbl (mk_lbl fn lbl))]) ]
    | Ll.Ret (_, None) ->
      [ (Movq, [Reg Rbp; Reg Rsp]);
        (Popq, [Reg Rbp]);
        (Retq, [])
      ]
    | Ll.Ret (_, Some op) ->
      let mov_ret = compile_operand ctxt (Reg Rax) op in
      mov_ret::[ (Movq, [Reg Rbp; Reg Rsp]);
        (Popq, [Reg Rbp]);
        (Retq, [])
      ]
    | Ll.Cbr (cond, then_lbl, else_lbl) ->
      let cond_reg = Reg Rax in
      let mov_cond = compile_operand ctxt cond_reg cond in
      [ mov_cond;
        (Cmpq, [Imm (Lit 1L); cond_reg]);
        (J Eq, [Imm (Lbl (mk_lbl fn then_lbl))]);
        (Jmp, [Imm (Lbl (mk_lbl fn else_lbl))])
      ]

(* compiling blocks --------------------------------------------------------- *)

(* We have left this helper function here for you to complete. 
   [fn] - the name of the function containing this block
   [ctxt] - the current context
   [blk]  - LLVM IR code for the block
*)
let compile_block (fn:string) (ctxt:ctxt) (blk:Ll.block) : ins list =
  let insns_code = List.flatten (List.map (compile_insn ctxt) blk.insns) in
  let term_code = compile_terminator fn ctxt (snd blk.term) in
  insns_code @ term_code

let compile_lbl_block fn lbl ctxt blk : elem =
  Asm.text (mk_lbl fn lbl) (compile_block fn ctxt blk)



(* compile_fdecl ------------------------------------------------------------ *)



(* We suggest that you create a helper function that computes the
   stack layout for a given function declaration.

   - each function argument should be copied into a stack slot
   - in this (inefficient) compilation strategy, each local id
     is also stored as a stack slot.
   - see the discussion about locals

*)

let stack_pos_from_i (i:int) : operand =
  (*i+1 since Rbp+0 contains the previous frames Rbp*)
  Ind3 (Lit (Int64.of_int ((i+1) * -8)), Rbp)

let uids_from_block (blk:Ll.block) : uid list =
  let useful_insts = List.filter (fun (_, insn) ->
    match insn with
    | Ll.Store _ -> false
    | _ -> true
  ) blk.insns in
  List.map fst useful_insts

let stack_layout (args : uid list) ((block, lbled_blocks):cfg) : layout =
  let local_uids = List.flatten (List.map (fun (blk) -> uids_from_block blk)
    (block::(List.map snd lbled_blocks))) in
  List.mapi (fun i uid -> (uid, stack_pos_from_i i)) (args @ local_uids)

(* The code for the entry-point of a function must do several things:

   - since our simple compiler maps local %uids to stack slots,
     compiling the control-flow-graph body of an fdecl requires us to
     compute the layout (see the discussion of locals and layout)

   - the function code should also comply with the calling
     conventions, typically by moving arguments out of the parameter
     registers (or stack slots) into local storage space.  For our
     simple compilation strategy, that local storage space should be
     in the stack. (So the function parameters can also be accounted
     for in the layout.)

   - the function entry code should allocate the stack storage needed
     to hold all of the local stack slots.
*)
let compile_fdecl (tdecls:(tid * ty) list) (name:string) ({ f_ty; f_param; f_cfg }:fdecl) : prog =
  let layout = stack_layout f_param f_cfg in
  let ctxt = { tdecls = tdecls; layout = layout } in
  let stack_size = List.length layout * 8 in
  let stack_offset = stack_size + (stack_size mod 16) in (*secure alignment*)
  let fixed_entry : ins list =
    [ (Pushq, [Reg Rbp]);
      (Movq, [Reg Rsp; Reg Rbp]);
      (Subq, [Imm (Lit (Int64.of_int stack_offset)); Reg Rsp])
    ] in
  let args_init : ins list =
    List.flatten (
      List.mapi (fun i uid ->
        let dest = lookup layout uid in
        let src = arg_loc i in
        let buffer_reg = Reg R10 in (*mov to buffer to ensure no mem->mem ops*)
        [(Movq, [src; buffer_reg]);
         (Movq, [buffer_reg; dest])]
      ) f_param
    ) in

  
  let (entry_block, lbled_blocks) = f_cfg in
    
  let entry_elem = Asm.gtext name (fixed_entry @ args_init @
    compile_block name ctxt entry_block) in
  let lbl_ins =
    List.map (fun (lbl, blk) -> compile_lbl_block name lbl ctxt blk) lbled_blocks 
  in
  
  entry_elem::lbl_ins



(* compile_gdecl ------------------------------------------------------------ *)
(* Compile a global value into an X86 global data declaration and map
   a global uid to its associated X86 label.
*)
let rec compile_ginit : ginit -> X86.data list = function
  | GNull     -> [Quad (Lit 0L)]
  | GGid gid  -> [Quad (Lbl (Platform.mangle gid))]
  | GInt c    -> [Quad (Lit c)]
  | GString s -> [Asciz s]
  | GArray gs | GStruct gs -> List.map compile_gdecl gs |> List.flatten
  | GBitcast (t1,g,t2) -> compile_ginit g

and compile_gdecl (_, g) = compile_ginit g


(* compile_prog ------------------------------------------------------------- *)
let compile_prog {tdecls; gdecls; fdecls} : X86.prog =
  let g = fun (lbl, gdecl) -> Asm.data (Platform.mangle lbl) (compile_gdecl gdecl) in
  let f = fun (name, fdecl) -> compile_fdecl tdecls name fdecl in
  (List.map g gdecls) @ (List.map f fdecls |> List.flatten)
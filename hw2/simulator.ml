(* X86lite Simulator *)

(* See the documentation in the X86lite specification, available on the 
   course web pages, for a detailed explanation of the instruction
   semantics.
*)

open X86

(* simulator machine state -------------------------------------------------- *)

let mem_bot = 0x400000L          (* lowest valid address *)
let mem_top = 0x410000L          (* one past the last byte in memory *)
let mem_size = Int64.to_int (Int64.sub mem_top mem_bot)
let nregs = 17                   (* including Rip *)
let ins_size = 8L                (* assume we have a 8-byte encoding *)
let exit_addr = 0xfdeadL         (* halt when m.regs(%rip) = exit_addr *)

(* Your simulator should raise this exception if it tries to read from or
   store to an address not within the valid address space. *)
exception X86lite_segfault

(* The simulator memory maps addresses to symbolic bytes.  Symbolic
   bytes are either actual data indicated by the Byte constructor or
   'symbolic instructions' that take up eight bytes for the purposes of
   layout.

   The symbolic bytes abstract away from the details of how
   instructions are represented in memory.  Each instruction takes
   exactly eight consecutive bytes, where the first byte InsB0 stores
   the actual instruction, and the next seven bytes are InsFrag
   elements, which aren't valid data.

   For example, the two-instruction sequence:
        at&t syntax             ocaml syntax
      movq %rdi, (%rsp)       Movq,  [~%Rdi; Ind2 Rsp]
      decq %rdi               Decq,  [~%Rdi]

   is represented by the following elements of the mem array (starting
   at address 0x400000):

       0x400000 :  InsB0 (Movq,  [~%Rdi; Ind2 Rsp])
       0x400001 :  InsFrag
       0x400002 :  InsFrag
       0x400003 :  InsFrag
       0x400004 :  InsFrag
       0x400005 :  InsFrag
       0x400006 :  InsFrag
       0x400007 :  InsFrag
       0x400008 :  InsB0 (Decq,  [~%Rdi])
       0x40000A :  InsFrag
       0x40000B :  InsFrag
       0x40000C :  InsFrag
       0x40000D :  InsFrag
       0x40000E :  InsFrag
       0x40000F :  InsFrag
       0x400010 :  InsFrag
*)
type sbyte = InsB0 of ins       (* 1st byte of an instruction *)
           | InsFrag            (* 2nd - 8th bytes of an instruction *)
           | Byte of char       (* non-instruction byte *)

(* memory maps addresses to symbolic bytes *)
type mem = sbyte array

(* Flags for condition codes *)
type flags = { mutable fo : bool
             ; mutable fs : bool
             ; mutable fz : bool
             }

(* Register files *)
type regs = int64 array

(* Complete machine state *)
type mach = { flags : flags
            ; regs : regs
            ; mem : mem
            }

(* simulator helper functions ----------------------------------------------- *)

(* The index of a register in the regs array *)
let rind : reg -> int = function
  | Rip -> 16
  | Rax -> 0  | Rbx -> 1  | Rcx -> 2  | Rdx -> 3
  | Rsi -> 4  | Rdi -> 5  | Rbp -> 6  | Rsp -> 7
  | R08 -> 8  | R09 -> 9  | R10 -> 10 | R11 -> 11
  | R12 -> 12 | R13 -> 13 | R14 -> 14 | R15 -> 15

(* Helper functions for reading/writing sbytes *)

(* Convert an int64 to its sbyte representation *)
let sbytes_of_int64 (i:int64) : sbyte list =
  let open Char in 
  let open Int64 in
  List.map (fun n -> Byte (shift_right i n |> logand 0xffL |> to_int |> chr))
           [0; 8; 16; 24; 32; 40; 48; 56]

(* Convert an sbyte representation to an int64 *)
let int64_of_sbytes (bs:sbyte list) : int64 =
  let open Char in
  let open Int64 in
  let f b i = match b with
    | Byte c -> logor (shift_left i 8) (c |> code |> of_int)
    | _ -> 0L
  in
  List.fold_right f bs 0L

(* Convert a string to its sbyte representation *)
let sbytes_of_string (s:string) : sbyte list =
  let rec loop acc = function
    | i when i < 0 -> acc
    | i -> loop (Byte s.[i]::acc) (pred i)
  in
  loop [Byte '\x00'] @@ String.length s - 1

(* Serialize an instruction to sbytes *)
let sbytes_of_ins (op, args:ins) : sbyte list =
  let check = function
    | Imm (Lbl _) | Ind1 (Lbl _) | Ind3 (Lbl _, _) -> 
      invalid_arg "sbytes_of_ins: tried to serialize a label!"
    | o -> ()
  in
  List.iter check args;
  [InsB0 (op, args); InsFrag; InsFrag; InsFrag;
   InsFrag; InsFrag; InsFrag; InsFrag]

(* Serialize a data element to sbytes *)
let sbytes_of_data : data -> sbyte list = function
  | Quad (Lit i) -> sbytes_of_int64 i
  | Asciz s -> sbytes_of_string s
  | Quad (Lbl _) -> invalid_arg "sbytes_of_data: tried to serialize a label!"


(* It might be useful to toggle printing of intermediate states of your 
   simulator. Our implementation uses this mutable flag to turn on/off
   printing.  For instance, you might write something like:

     [if !debug_simulator then print_endline @@ string_of_ins u; ...]

*)
let debug_simulator = ref false
let debug_sim_verbose = ref false

(* Interpret a condition code with respect to the given flags. *)
let interp_cnd {fo; fs; fz} : cnd -> bool = fun x -> 
  match x with
    | Eq -> fz
    | Neq -> not fz
    | Gt -> (not fz) && (fs = fo)
    | Ge -> fs = fo
    | Lt -> fs <> fo
    | Le -> (fs <> fo) || (fz)

(* Maps an X86lite address into Some OCaml array index,
   or None if the address is not within the legal address space. *)
let map_addr (addr:quad) : int option =
  if Int64.sub addr mem_bot < 0L ||
     Int64.sub addr mem_top >= 0L then None
  else Some (Int64.to_int (Int64.sub addr mem_bot))

(* Simulates one step of the machine:
    - fetch the instruction at %rip
    - compute the source and/or destination information from the operands
    - simulate the instruction semantics
    - update the registers and/or memory appropriately
    - set the condition flags
*)

let step (m:mach) : unit =
  let read_from_mem (addr: quad) : int64 =
    match map_addr addr with
      | Some off -> 
          let bytes_of_mem : sbyte list = Array.to_list @@ Array.sub m.mem off 8 in
          int64_of_sbytes bytes_of_mem
      | None -> raise (
        if !debug_simulator then
          print_endline ("segfault on read at address " ^ Int64.to_string addr);
        X86lite_segfault)
  in

  let write_to_mem (addr: quad) (value: int64) : unit =
    match map_addr addr with
      | Some off -> 
          let bytes_of_val : sbyte array = Array.of_list @@ sbytes_of_int64 value in
          (* our mem model is sbyte array*)
          Array.blit bytes_of_val 0 m.mem off 8;
          ()
      | None -> raise (
        if !debug_simulator then
          print_endline ("segfault on write at address " ^ Int64.to_string addr);
        X86lite_segfault)
  in

  (* returns read and write func to operands*)
  let operand_handler (oper: operand) : (unit -> int64) * (int64 -> unit) =
    match oper with
      | Reg r -> 
          let read_reg () = m.regs.(rind r) in
          let write_reg v = m.regs.(rind r) <- v in
          (read_reg, write_reg)
      | Imm (Lit i) -> 
          let read_imm () = i in
          let write_imm _ = (
            if !debug_simulator then
              print_endline "warning: tried to write to an immediate value";
            raise X86lite_segfault) in
          (read_imm, write_imm)
      | Ind1 (Lit addr) -> 
          let read_mem () = read_from_mem addr in
          let write_mem v = write_to_mem addr v in
          (read_mem, write_mem)
      | Ind2 r -> 
          let addr = m.regs.(rind r) in
          let read_mem () = read_from_mem addr in
          let write_mem v = write_to_mem addr v in
          (read_mem, write_mem)
      | Ind3 (Lit offset, r) -> 
          let addr = Int64.add offset m.regs.(rind r) in
          let read_mem () = read_from_mem addr in
          let write_mem v = write_to_mem addr v in
          (read_mem, write_mem)
      | _ -> failwith "operand_handler: illegal operation"
  in
  
let most_sig_bit (arg: int64) : int64 =
    Int64.logand (Int64.shift_right arg 63) 1L in
  (* update flags based on result*)
  let handle_art (res: int64) (overflow: bool) : unit =
    m.flags.fz <- (res = 0L);
    m.flags.fs <- (res < 0L);
    m.flags.fo <- overflow
    (* overflow should only happen on addition with 2 positive or negaitve numbers and opposite result
    we can express everything as addition *)
    in

  let rec exec_ins (instr: ins) : unit =
    match instr with
      | (Pushq, [dst]) -> (
        m.regs.(rind Rsp) <- Int64.sub m.regs.(rind Rsp) 8L;
        let (read_reg, _) = operand_handler dst in
        let rsp_offset = map_addr (m.regs.(rind Rsp)) in
        match rsp_offset with
          | Some off -> 
              let bytes_of_reg : sbyte array = Array.of_list @@ sbytes_of_int64 (read_reg ()) in
              (* our mem model is sbyte array*)
              Array.blit bytes_of_reg 0 m.mem off 8;
              ()
          | None -> (
            if !debug_simulator then
              print_endline ("segfault on write at address " ^ Int64.to_string m.regs.(rind Rsp));
            raise X86lite_segfault)
      )
      | (Popq, [reg]) -> (
        let rsp_offset = map_addr (m.regs.(rind Rsp)) in
        let ( _, write_reg) = operand_handler reg in
        match rsp_offset with
          | Some off -> 
              let bytes_of_mem : sbyte list = Array.to_list @@ Array.sub m.mem off 8 in
              write_reg @@ int64_of_sbytes bytes_of_mem;
              m.regs.(rind Rsp) <- Int64.add m.regs.(rind Rsp) 8L;
              ()
          | None -> raise X86lite_segfault
      )
      | (Movq, ops) -> (
        (* match operands*)
        match ops with
          | [src; dst] -> (
              let (read_src, _) = operand_handler src in
              let (_, write_dst) = operand_handler dst in
              write_dst (read_src ())
            )
          | _ -> (
            if !debug_simulator then
              print_endline "error: movq instruction has invalid operands";
            raise X86lite_segfault)
      )
      | (Leaq, ops) -> (
        match ops with
            [Ind1 (Lit addr); Reg reg] -> 
                m.regs.(rind reg) <- addr
          | [Ind2 r; Reg reg] -> 
              m.regs.(rind reg) <- m.regs.(rind r)
          | [Ind3 (Lit offset, r); Reg reg] ->
              m.regs.(rind reg) <- Int64.add offset m.regs.(rind r)
          | _ -> (
            if !debug_simulator then
              print_endline "error: leaq instruction has invalid operands";
            raise X86lite_segfault)
      )
      | (Incq, [src]) -> ( (*Incq is just addition with 1*)
          exec_ins (Addq, [Imm (Lit 1L); src])
      )
      | (Decq, [src]) -> (
        exec_ins (Addq, [Imm(Lit (-1L)); src])
      )
      | (Negq, src) -> (
          let (read_src, write_src) = operand_handler (List.hd src) in
          let res = Int64.neg (read_src ()) in
          write_src res;
          handle_art res (read_src () = Int64.min_int)
      )
      | (Addq, [src; dst]) -> (
          let (read_src, _) = operand_handler src in
          let (read_dst, write_dst) = operand_handler dst in
          let src_val = read_src () in
          let dst_val = read_dst () in
          let res = Int64.add dst_val src_val in
          write_dst res;
          (* handle overflow / flag setting after in case we throw exceptions in writing*)
          let overflow = 
            (src_val > 0L && dst_val > 0L && res < 0L) ||
            (src_val < 0L && dst_val < 0L && res > 0L)
          in
          handle_art res overflow;
      )
      | (Subq, [src; dst]) -> (
          let (read_src, _) = operand_handler src in
          let (read_dst, write_dst) = operand_handler dst in
          let src_val = read_src () in
          let dst_val = read_dst () in
          let res = Int64.sub dst_val src_val in
          write_dst res;
          let overflow = 
            (src_val < 0L && dst_val > 0L && res < 0L) ||
            (src_val > 0L && dst_val < 0L && res > 0L) ||
            (src_val = Int64.min_int)
          in
          handle_art res overflow;
      )
      | (Imulq, [src; dst]) -> (
          let (read_src, _) = operand_handler src in
          let (read_dst, write_dst) = operand_handler dst in
          let src_val = read_src () in
          let dst_val = read_dst () in
          let res = Int64.mul dst_val src_val in
          (* check overflow by division testing*)
          if src_val <> 0L && Int64.div res src_val <> dst_val then
            (* note all is undefined except overflow, so just ignore them*)
            m.flags.fo <- true
          else
            m.flags.fo <- false;
          write_dst res
      )
      | (Notq, [dst]) -> (
        let (read_dst, write_dst) = operand_handler dst in
        let read_val = read_dst () in
        write_dst (Int64.logxor read_val (Int64.neg (1L))) 
      )
      | (Andq, [src; dst]) -> (
        let (read_dst, write_dst) = operand_handler dst in
        let (read_src, _) = operand_handler src in
        let res = (Int64.logand (read_src ()) (read_dst ())) in
        handle_art res false;
        write_dst res
      )
      | (Orq, [src; dst]) -> (
        let (read_dst, write_dst) = operand_handler dst in
        let (read_src, _) = operand_handler src in
        let res = (Int64.logor (read_src ()) (read_dst ())) in
        handle_art res false;
        write_dst res
      )
      | (Xorq, [src; dst]) -> (
        let (read_dst, write_dst) = operand_handler dst in
        let (read_src, _) = operand_handler src in
        let res = (Int64.logxor (read_src ()) (read_dst ())) in
        handle_art res false;
        write_dst res
      )
      | (Sarq, [src; dst]) -> (
        (*match src with
            | Imm _ -> ()
            | Reg Rcx -> ()
            | _ -> (
              if !debug_simulator then
                print_endline "Attempted Sarq with illegal operands";
              raise X86lite_segfault
            );*)
        let (read_src, _) = operand_handler src in
        let (read_dst, write_dst) = operand_handler dst in
        let (src_val, dst_val) = (read_src (), read_dst ()) in 
        let res = (Int64.shift_right dst_val @@ Int64.to_int src_val) in
        if src_val <> 0L then (
            handle_art res m.flags.fo;
            if src_val = 1L then
              m.flags.fo <- false
          (* we cant use general function*));
        write_dst res
      )
      | (Shlq, [src; dst]) -> (
        (*match src with
            | Imm _ -> ()
            | Reg Rcx -> ()
            | _ -> (
              if !debug_simulator then
                print_endline "Attempted Shlq with illegal operands";
              raise X86lite_segfault
            );*)
        let (read_src, _) = operand_handler src in
        let (read_dst, write_dst) = operand_handler dst in
        let (src_val, dst_val) = (read_src (), read_dst ()) in 
        let res = (Int64.shift_left dst_val @@ Int64.to_int src_val) in
        if src_val <> 0L then (
            m.flags.fs <- (res < 0L);              
            m.flags.fz <- (res = 0L);  
            if src_val = 1L then
              m.flags.fo <- (most_sig_bit dst_val <> most_sig_bit res) (*msb res is exactly 2nd most sig bit of dst_val*)
            );
        write_dst res
      )
      | (Shrq, [src; dst]) -> (
        (*match src with
            | Imm _ -> ()
            | Reg Rcx -> ()
            | _ -> (
              if !debug_simulator then
                print_endline "Attempted Shlq with illegal operands";
              raise X86lite_segfault
            );*)
        let (read_src, _) = operand_handler src in
        let (read_dst, write_dst) = operand_handler dst in
        let (src_val, dst_val) = (read_src (), read_dst ()) in 
        let res = (Int64.shift_right_logical dst_val @@ Int64.to_int src_val) in
        if src_val <> 0L then (
            m.flags.fs <- most_sig_bit dst_val = 1L;
            m.flags.fz <- res = 0L;
            m.flags.fo <- (if src_val = 1L then (most_sig_bit dst_val = 1L) else m.flags.fo)
          (* we cant use general function*));
        write_dst res
      )
      | (Set condition, [dst]) -> (
        let cond_eval = interp_cnd m.flags condition in
        let (read_dst, write_dst) = operand_handler dst in
        let cleaned_dst = Int64.logand (read_dst ()) (0xFFFFFFFFFFFFFF00L) in
        if cond_eval then
          write_dst (Int64.logor cleaned_dst (1L))
        else
          write_dst cleaned_dst
      )
      | (Cmpq, [src; dst]) -> (
          (* we cannot just reuse subq since it reads to dst
          maybe it should instead compute result and update in step??*)
          let (read_src, _) = operand_handler src in
          let (read_dst, _) = operand_handler dst in
          let (src_val, dst_val) = (read_src (), read_dst ()) in
          let res = Int64.sub dst_val src_val in
          let overflow = 
            (src_val < 0L && dst_val > 0L && res < 0L) ||
            (src_val > 0L && dst_val < 0L && res > 0L) ||
            (src_val = Int64.min_int)
            in
          handle_art res overflow;
      )
      | (Jmp, [src]) -> (
          let (read_src, _) = operand_handler src in
          (* remove ins-size since we increase those afterwards*)
          m.regs.(rind Rip) <- Int64.sub (read_src ()) ins_size
      )
      | (J condition, [src]) -> (
          let cond_eval = interp_cnd m.flags condition in
          if cond_eval then
            let (read_src, _) = operand_handler src in
            m.regs.(rind Rip) <- Int64.sub (read_src ()) ins_size
          else ()
      )
      | (Callq, [src]) -> (
          let ret_addr = Int64.add m.regs.(rind Rip) ins_size in
          m.regs.(rind Rsp) <- Int64.sub m.regs.(rind Rsp) 8L;
          let (_, write_stk) = operand_handler (Ind2 Rsp) in
          write_stk ret_addr; (* write return addr to stack*)
          exec_ins (Jmp, [src])
      )
      | (Retq, []) -> (
          let (read_stk, _) = operand_handler (Ind2 Rsp) in
          let ret_addr = read_stk () in
          m.regs.(rind Rsp) <- Int64.add m.regs.(rind Rsp) 8L;
          m.regs.(rind Rip) <- Int64.sub ret_addr ins_size
      )
      | _ -> failwith ("exec_ins: unimplemented instruction " ^ X86.string_of_ins instr)
    in

  let rip_offset = map_addr (m.regs.(rind Rip)) in
  match rip_offset with
    | Some off -> (
        match m.mem.(off) with
          | InsB0 ins -> 
            if !debug_simulator && !debug_sim_verbose then
              print_endline @@ "Executing: " ^ X86.string_of_ins ins;
            exec_ins ins;
            m.regs.(rind Rip) <- Int64.add m.regs.(rind Rip) ins_size
          | _ -> (* we have an in-range addr, but not offset to an instruction*)
            (
              if !debug_simulator then
                print_endline ("segfault on read at address " ^ Int64.to_string m.regs.(rind Rip));
              raise X86lite_segfault)
          )
    | None -> raise X86lite_segfault

(* Runs the machine until the rip register reaches a designated
   memory address. Returns the contents of %rax when the 
   machine halts. *)
let run (m:mach) : int64 = 
  while m.regs.(rind Rip) <> exit_addr do step m done;
  m.regs.(rind Rax)

(* assembling and linking --------------------------------------------------- *)

(* A representation of the executable *)
type exec = { entry    : quad              (* address of the entry point *)
            ; text_pos : quad              (* starting address of the code *)
            ; data_pos : quad              (* starting address of the data *)
            ; text_seg : sbyte list        (* contents of the text segment *)
            ; data_seg : sbyte list        (* contents of the data segment *)
            }

(* Assemble should raise this when a label is used but not defined *)
exception Undefined_sym of lbl

(* Assemble should raise this when a label is defined more than once *)
exception Redefined_sym of lbl

(* Convert an X86 program into an object file:
   - separate the text and data segments
   - compute the size of each segment
      Note: the size of an Asciz string section is (1 + the string length)
            due to the null terminator

   - resolve the labels to concrete addresses and 'patch' the instructions to 
     replace Lbl values with the corresponding Imm values.

   - the text segment starts at the lowest address
   - the data segment starts after the text segment

  HINT: List.fold_left and List.fold_right are your friends.
 *)
let assemble (p:prog) : exec =
  let patch_instruction (lblhash) ((opcode, op_list): ins): ins =
    let oprand_list_patched = List.map (
      fun (x: operand) : operand ->
        match x with
          | Imm (Lbl l) -> (
              try Imm (Lit (Hashtbl.find lblhash l))
              with Not_found -> raise (Undefined_sym l)
            )
          | Ind1 (Lbl l) -> (
              try Ind1 (Lit (Hashtbl.find lblhash l))
              with Not_found -> raise (Undefined_sym l)
            )
          | Ind3 (Lbl l, r) -> (
              try Ind3 (Lit (Hashtbl.find lblhash l), r)
              with Not_found -> raise (Undefined_sym l)
            )
          | _ -> x
    ) op_list in
    (opcode, oprand_list_patched) in
  let len_of_data (x: data) =
    match x with
      | Quad (Lit _) -> 8
      | Asciz s -> String.length s + 1
      | Quad (Lbl _) -> invalid_arg "assemble: tried to serialize a label!"
  in

  let offset_sum (x: int64 list) (init: int64) : int64 list =
    let sum = ref init in
    List.map (fun x -> sum := Int64.add !sum x; Int64.sub !sum x) x
  in
  let text_segments : elem list =
    List.filter (fun x -> match x.asm with
      Text _ -> true
      | Data _ -> false) p in
  let data_segments : elem list =
    List.filter (fun x -> match x.asm with
      Text _ -> false
      | Data _ -> true) p in

  let text_lengths: int64 list =
    List.map (fun x -> match x.asm with
      Text in_list -> Int64.mul ins_size (Int64.of_int (List.length in_list))
      | Data _ -> failwith "assemble: tried to serialize a data segment in text lengths") text_segments in
    
  let data_lengths : int64 list =
    List.map (fun x -> match x.asm with
      Text _ -> failwith "assemble: tried to serialize a text segment in data lengths"
      | Data in_list -> List.fold_left (fun acc x -> Int64.add acc (Int64.of_int (len_of_data x))) 0L in_list
    ) data_segments in
  let text_offset = mem_bot in
  let data_offset = List.fold_left (fun acc x -> Int64.add acc x) text_offset text_lengths in
  let offset_text_blocks = offset_sum text_lengths text_offset in
  let offset_data_blocks = offset_sum data_lengths data_offset in
  let text_offset_pairs = List.combine text_segments offset_text_blocks in
  let data_offset_pairs = List.combine data_segments offset_data_blocks in
  let offset_to_pairs ((x, offset): (elem * int64)): (lbl * int64) =
    (x.lbl, offset) in
  let list_of_labels = List.map (fun x -> x.lbl) p in
  let rec check_redefined (lst: lbl list) (seen: lbl list) =
    match lst with
      | [] -> ()
      | h::t -> if List.mem h seen then raise (Redefined_sym h)
                else check_redefined t (h::seen) in
  check_redefined list_of_labels [];
  let lblhash = Hashtbl.of_seq (
    List.to_seq (
      List.map offset_to_pairs text_offset_pairs @ 
      List.map offset_to_pairs data_offset_pairs)) in
  (* use this hashtable to resolve labels to offsets*)

  (* possibly use below to list.map over the ins_list to remove all label imm arguments *)
  let resolve_blocks (x: elem) : elem =
      {
        lbl = x.lbl;
        global = x.global;
        asm = match x.asm with 
          Data _ -> failwith "assemble: tried to resolve a data block with linked labels"
          | Text ins_list -> (
              Text (List.map (patch_instruction lblhash) ins_list)
            )
      } in
  let text_blocks_resolved = List.map resolve_blocks text_segments in
  let data_blocks_resolved = data_segments in

  {
    entry = (try Hashtbl.find lblhash "main" 
             with Not_found -> raise (Undefined_sym "main"));
    text_pos = text_offset;
    data_pos = data_offset;
    text_seg = List.flatten (List.map (fun x -> match x.asm with
      Text ins_list -> List.flatten (List.map sbytes_of_ins ins_list)
      | Data _ -> failwith "Tried to flatten data in the text segment element") text_blocks_resolved);
    data_seg = List.flatten (List.map (fun x -> match x.asm with
      Text _ -> failwith "tried to flatten text in the data segment element"
      | Data data_list -> List.flatten (List.map   sbytes_of_data data_list)) data_blocks_resolved)
  }

(* Convert an object file into an executable machine state. 
    - allocate the mem array
    - set up the memory state by writing the symbolic bytes to the 
      appropriate locations 
    - create the inital register state
      - initialize rip to the entry point address
      - initializes rsp to the last word in memory 
      - the other registers are initialized to 0
    - the condition code flags start as 'false'

  Hint: The Array.make, Array.blit, and Array.of_list library functions 
  may be of use.
*)
let load {entry; text_pos; data_pos; text_seg; data_seg} : mach =
  (* allocate memory to all 0*)
  let mem = Array.make mem_size (Byte '\x00') in

  (* copy text segment *)
  let text_off = Int64.to_int (Int64.sub text_pos mem_bot) in
  let text_len = List.length text_seg in
  Array.blit (Array.of_list text_seg) 0 mem text_off text_len;

  (* copy data segment *)
  let data_off = Int64.to_int (Int64.sub data_pos mem_bot) in
  let data_len = List.length data_seg in
  Array.blit (Array.of_list data_seg) 0 mem data_off data_len;

  (* place exit_addr at the top of memory (stack sentinel) *)
  let exit_off = mem_size - 8 in
  Array.blit (Array.of_list (sbytes_of_int64 exit_addr)) 0 mem exit_off 8;

  (* init registers *)
  let regs = Array.make nregs 0L in
  regs.(rind Rip) <- entry;
  regs.(rind Rsp) <- Int64.add mem_bot (Int64.of_int exit_off);

  (* init flags *)
  let flags = { fo = false; fs = false; fz = false } in

  { flags = flags; regs = regs; mem = mem }
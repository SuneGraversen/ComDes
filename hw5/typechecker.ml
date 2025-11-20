open Ast
open Astlib
open Tctxt

(* Error Reporting ---------------------------------------------------------- *)
(* NOTE: Use type_error to report error messages for ill-typed programs. *)

exception TypeError of string

let type_error (l : 'a node) err = 
  let (_, (s, e), _) = l.loc in
  raise (TypeError (Printf.sprintf "[%d, %d] %s" s e err))


(* initial context: G0 ------------------------------------------------------ *)
(* The Oat types of the Oat built-in functions *)
let builtins =
  [ "array_of_string",  ([TRef RString],  RetVal (TRef(RArray TInt)))
  ; "string_of_array",  ([TRef(RArray TInt)], RetVal (TRef RString))
  ; "length_of_string", ([TRef RString],  RetVal TInt)
  ; "string_of_int",    ([TInt], RetVal (TRef RString))
  ; "string_cat",       ([TRef RString; TRef RString], RetVal (TRef RString))
  ; "print_string",     ([TRef RString],  RetVoid)
  ; "print_int",        ([TInt], RetVoid)
  ; "print_bool",       ([TBool], RetVoid)
  ]

(* binary operation types --------------------------------------------------- *)
let typ_of_binop : Ast.binop -> Ast.ty * Ast.ty * Ast.ty = function
  | Add | Mul | Sub | Shl | Shr | Sar | IAnd | IOr -> (TInt, TInt, TInt)
  | Lt | Lte | Gt | Gte -> (TInt, TInt, TBool)
  | And | Or -> (TBool, TBool, TBool)
  | Eq | Neq -> failwith "typ_of_binop called on polymorphic == or !="

(* unary operation types ---------------------------------------------------- *)
let typ_of_unop : Ast.unop -> Ast.ty * Ast.ty = function
  | Neg | Bitnot -> (TInt, TInt)
  | Lognot       -> (TBool, TBool)

(* subtyping ---------------------------------------------------------------- *)
(* Decides whether H |- t1 <: t2 
    - assumes that H contains the declarations of all the possible struct types

    - you will want to introduce addition (possibly mutually recursive) 
      helper functions to implement the different judgments of the subtyping
      relation. We have included a template for subtype_ref to get you started.
      (Don't forget about OCaml's 'and' keyword.)
*)
let rec subtype (c : Tctxt.t) (t1 : Ast.ty) (t2 : Ast.ty) : bool =
  match t1 with
      TInt -> (function TInt -> true | _ -> false) t2
    | TBool -> (function TBool -> true | _ -> false) t2
    | TNullRef rty1 -> 
        (function
          | TNullRef rty2 -> subtype_ref c (rty1) (rty2)
          | _ -> false) t2
    | TRef rty1 -> (function 
      | TRef rty2 | TNullRef rty2 -> subtype_ref c (rty1) (rty2)
      | _ -> false) t2
    
(* Decides whether H |-r ref1 <: ref2 *)
and subtype_ref (c : Tctxt.t) (t1 : Ast.rty) (t2 : Ast.rty) : bool =
  let rec struct_sub (c : Tctxt.t) (s1 : Ast.id) (s2 : Ast.id) : bool =
    let rec inner_aux (flds2: Ast.field list) : bool =
      match flds2 with
      | [] -> true
      | h::t -> 
        match Tctxt.lookup_field_option s1 h.fieldName c with
        | None -> false
        | Some ty1 ->
          if ty1 = h.ftyp then inner_aux t else false in
    try 
      let (st2_def) = Tctxt.lookup_struct s2 c in
      (* each element in t2 must be present in t1*)
      inner_aux st2_def
    with Not_found -> false in
    

  match t1 with
    RString -> (function RString -> true | _ -> false) t2
    | RArray ty1 -> (function 
        | RArray ty2 -> ty1 = ty2 (*invariant arrays*)
        | _ -> false) t2
    | RStruct s1 -> (function 
        | RStruct s2 -> struct_sub c s1 s2
        | _ -> false) t2
    | RFun (arg_tys1, ret_ty1) -> (function
        | RFun (arg_tys2, ret_ty2) -> 
          let args_contravariant =
            List.length arg_tys1 = List.length arg_tys2 &&
            List.fold_left (fun acc (ty1, ty2) -> acc && if (subtype c ty2 ty1) then true 
              else false
              ) true (List.combine arg_tys1 arg_tys2) in
            let ret_covariant = subtype_rt c ret_ty1 ret_ty2  in
            args_contravariant && ret_covariant
        | _ -> false) t2
(* Decides whether H |-r? ref1 <: ref2  (nullable references) *)
and subtype_rt (c : Tctxt.t) (t1 : Ast.ret_ty) (t2 : Ast.ret_ty) : bool =
  match t1 with
    RetVoid -> (function RetVoid -> true | _ -> false) t2
    | RetVal retty1 -> 
      (function
        RetVal retty2 -> subtype c retty1 retty2
        | RetVoid -> false) t2


(* well-formed types -------------------------------------------------------- *)
(* Implement a (set of) functions that check that types are well formed according
   to the H |- t and related inference rules

    - the function should succeed by returning () if the type is well-formed
      according to the rules

    - the function should fail using the "type_error" helper function if the 
      type is not well-formed

    - l is just an ast node that provides source location information for
      generating error messages (it's only needed for the type_error generation)

    - tc contains the structure definition context
 *)
let rec typecheck_ty (l : 'a Ast.node) (tc : Tctxt.t) (t : Ast.ty) : unit =
  match t with 
    TInt | TBool -> ()
    | TRef rty | TNullRef rty -> typecheck_ref l tc rty
and typecheck_ref (l : 'a Ast.node) (tc : Tctxt.t) (t : Ast.rty) : unit =
  match t with
    RString -> ()
    | RArray inner_ty -> typecheck_ty l tc inner_ty
    | RStruct struct_id -> 
      (match (lookup_struct_option struct_id tc) with
        Some _ -> ()
        | None -> ignore (type_error l "Struct "^struct_id ^" not found"))
    | RFun (arg_tys, ret_ty) ->
      let _ = typecheck_rt l tc ret_ty in
      List.fold_left (fun _ arg -> typecheck_ty l tc arg) () arg_tys
and typecheck_rt (l : 'a Ast.node) (tc : Tctxt.t) (t : Ast.ret_ty) : unit =
  match t with
     RetVoid -> ()
    | RetVal ty -> typecheck_ty l tc ty

(* typechecking expressions ------------------------------------------------- *)
(* Typechecks an expression in the typing context c, returns the type of the
   expression.  This function should implement the inference rules given in the
   oad.pdf specification.  There, they are written:

       H; G; L |- exp : t

   See tctxt.ml for the implementation of the context c, which represents the
   four typing contexts: H - for structure definitions G - for global
   identifiers L - for local identifiers

   Returns the (most precise) type for the expression, if it is type correct
   according to the inference rules.

   Uses the type_error function to indicate a (useful!) error message if the
   expression is not type correct.  The exact wording of the error message is
   not important, but the fact that the error is raised, is important.  (Our
   tests also do not check the location information associated with the error.)

   Notes: - Structure values permit the programmer to write the fields in any
   order (compared with the structure definition).  This means that, given the
   declaration struct T { a:int; b:int; c:int } The expression new T {b=3; c=4;
   a=1} is well typed.  (You should sort the fields to compare them.)

*)
let rec typecheck_exp (c : Tctxt.t) (e : Ast.exp node) : Ast.ty =
  match e.elt with 
    | CNull rty -> ignore (typecheck_ref e c rty = ()); TNullRef rty
    | CBool _ -> TBool
    | CInt _ -> TInt
    | CStr _ -> TRef RString
    (* BOPs and UOPs *)
    | Bop (binop, lhs, rhs) -> (
      let lhs_typ = typecheck_exp c lhs in
      let rhs_typ = typecheck_exp c rhs in
      (* we need to handle neq and eq differently*)
      match binop with
        | Eq -> 
          if (subtype c lhs_typ rhs_typ && subtype c rhs_typ lhs_typ) then TBool
            else type_error e "Equality operands must be of the same type"
        | Neq -> 
          if (subtype c lhs_typ rhs_typ && subtype c rhs_typ lhs_typ) then TBool
            else type_error e "Inequality operands must be of the same type"
        | _ -> 
          let (lhs_typ_exp, rhs_typ_exp, ret_typ) = typ_of_binop binop in
          if not (lhs_typ = lhs_typ_exp) then type_error e "Left-hand side type mismatch";
          if not (rhs_typ = rhs_typ_exp) then type_error e "Right-hand side type mismatch";
          ret_typ)
    | Uop (unop, exp) ->
      let (exp_typ_exp, ret_typ) = typ_of_unop unop in
      let exp_typ = typecheck_exp c exp in
      if not (exp_typ = exp_typ_exp) then type_error e "Operand type mismatch";
      ret_typ
    | Id id -> (
      match Tctxt.lookup_option id c with
        | Some ty -> ty
        | None -> type_error e ("Id: " ^ id ^ " is not present in scope") )
    | CArr (prim_ty, exp_list) -> (
      ignore (typecheck_ty e c prim_ty);
      let exp_types = List.map (fun x -> typecheck_exp c x) exp_list in
      ignore (List.fold_left (fun acc x -> acc && (subtype c x prim_ty)) true exp_types);
      (* no exceptions thrown through raise_error => valid*)
      TRef (RArray prim_ty) )
    | NewArr (prim_ty, len_exp, free_id, init_exp) -> (
      typecheck_ty e c prim_ty;
      (* check that free_id is not in scope *)
      (Tctxt.lookup_option free_id c |> function
      | Some _ -> type_error e ("Free identifier " ^ free_id ^ " is already in scope")
      | None -> ());
      let len_ty = typecheck_exp c len_exp in
      if not (len_ty = TInt) then
        type_error e "Length expression must be of type int";
      let init_ty = typecheck_exp c init_exp in
      if not (subtype (add_local c free_id TInt) init_ty prim_ty) then
        type_error e "Initializer expression must be of the array element type";
      TRef (RArray prim_ty) )
    | Index (arr_exp, index_exp) ->
      let index_ty = typecheck_exp c index_exp in
      if not (subtype c index_ty TInt) then
        type_error e "Index expression must be of type int";
      let arr_ty = typecheck_exp c arr_exp in
      (match arr_ty with
       | TRef (RArray elem_ty) -> elem_ty
       | _ -> type_error e "Indexing a non-array type")
    | Length (arr_exp) ->
      let arr_ty = typecheck_exp c arr_exp in
      (match arr_ty with
       | TRef (RArray _) -> TInt
       | _ -> type_error e "Length applied to a non-array type")
    | CStruct (struct_id, field_exp_pairs) -> (
      match lookup_struct_option struct_id c with
        | None ->
          type_error e ("Struct " ^ struct_id ^ " is not defined")
        | Some struct_fields -> 
          let sorted_fields_def = List.sort (fun f1 f2 -> String.compare f1.fieldName f2.fieldName) struct_fields in
          let sorted_fields_exp = List.sort (fun (fname1, _) (fname2, _) -> String.compare fname1 fname2) (field_exp_pairs) in
          if List.length sorted_fields_def <> List.length sorted_fields_exp then
            type_error e "Struct field count mismatch"
          else
            List.iter2 (fun def_field (exp_field_name, exp_field_exp) ->
              if def_field.fieldName <> exp_field_name then
                type_error e ("Struct field name mismatch: expected " ^ def_field.fieldName ^ " but got " ^ exp_field_name)
              else
                let exp_field_typ = typecheck_exp c exp_field_exp in
                if not (subtype c exp_field_typ def_field.ftyp) then
                  type_error e ("Struct field type mismatch for field " ^ def_field.fieldName)
            ) sorted_fields_def sorted_fields_exp;
          TRef (RStruct struct_id)
    )
    | Proj (struct_exp, field_name) -> (
      let struct_ty = typecheck_exp c struct_exp in
      match struct_ty with
      | TRef (RStruct struct_id) -> (
        match lookup_struct_option struct_id c with
        | None -> type_error e ("Struct " ^ struct_id ^ " is not defined")
        | Some struct_fields -> (
          match List.find_opt (fun f -> f.fieldName = field_name) struct_fields with
          | None -> type_error e ("Field " ^ field_name ^ " not found in struct " ^ struct_id)
          | Some field -> field.ftyp
        )
      )
      | _ -> type_error e "Projection applied to a non-struct type"
    )
    | Call (func_exp, arg_list) -> (
      let func_typ = typecheck_exp c func_exp in
      match func_typ with
        | TRef (RFun (def_arg_types, ret_ty)) -> (
          if not (List.length def_arg_types = List.length arg_list) then
            type_error e "Argument count mismatch"
          else
            List.iter2 (fun def_arg_ty arg_exp ->
              let arg_ty = typecheck_exp c arg_exp in
              if not (subtype c arg_ty def_arg_ty) then
                type_error e "Argument type mismatch"
            ) def_arg_types arg_list;
            match ret_ty with
              | RetVoid -> type_error e "Void function called in expression"
              | RetVal ty -> ty
        )
        | _ -> type_error e "Calling a non-function type"
    )

(* statements --------------------------------------------------------------- *)

(* Typecheck a statement 
   This function should implement the statement typechecking rules from oat.pdf.  

   Inputs:
    - tc: the type context
    - s: the statement node
    - to_ret: the desired return type (from the function declaration)

   Returns:
     - the new type context (which includes newly declared variables in scope
       after this statement
     - A boolean indicating the return behavior of a statement:
        false:  might not return
        true: definitely returns 

        in the branching statements, both branches must definitely return

        Intuitively: if one of the two branches of a conditional does not 
        contain a return statement, then the entier conditional statement might 
        not return.
  
        looping constructs never definitely return 

   Uses the type_error function to indicate a (useful!) error message if the
   statement is not type correct.  The exact wording of the error message is
   not important, but the fact that the error is raised, is important.  (Our
   tests also do not check the location information associated with the error.)

   - You will probably find it convenient to add a helper function that implements the 
     block typecheck rules.
*)
let rec typecheck_stmt (tc : Tctxt.t) (s:Ast.stmt node) (to_ret:ret_ty) : Tctxt.t * bool =
  failwith "todo: implement typecheck_stmt"


(* struct type declarations ------------------------------------------------- *)
(* Here is an example of how to implement the TYP_TDECLOK rule, which is 
   is needed elswhere in the type system.
 *)

(* Helper function to look for duplicate field names *)
let rec check_dups fs =
  match fs with
  | [] -> false
  | h :: t -> (List.exists (fun x -> x.fieldName = h.fieldName) t) || check_dups t

let typecheck_tdecl (tc : Tctxt.t) id fs  (l : 'a Ast.node) : unit =
  if check_dups fs
  then type_error l ("Repeated fields in " ^ id) 
  else List.iter (fun f -> typecheck_ty l tc f.ftyp) fs

(* function declarations ---------------------------------------------------- *)
(* typecheck a function declaration 
    - extends the local context with the types of the formal parameters to the 
      function
    - typechecks the body of the function (passing in the expected return type
    - checks that the function actually returns
*)
let typecheck_fdecl (tc : Tctxt.t) (f : Ast.fdecl) (l : 'a Ast.node) : unit =
  failwith "todo: typecheck_fdecl"

(* creating the typchecking context ----------------------------------------- *)

(* The following functions correspond to the
   judgments that create the global typechecking context.

   create_struct_ctxt: - adds all the struct types to the struct 'H'
   context (checking to see that there are no duplicate fields

     H |-s prog ==> H'


   create_function_ctxt: - adds the the function identifiers and their
   types to the 'G' context (ensuring that there are no redeclared
   function identifiers)

     H ; G1 |-f prog ==> G2


   create_global_ctxt: - typechecks the global initializers and adds
   their identifiers to the 'G' global context

     H ; G1 |-g prog ==> G2    


   NOTE: global initializers may mention function identifiers as
   constants, but can't mention other global values *)

let create_struct_ctxt (p:Ast.prog) : Tctxt.t =
  let struct_decls_filter = List.filter (fun x -> match x with Ast.Gtdecl _ -> true | _ -> false) p in
  let struct_decls = List.map (fun x -> match x with Ast.Gtdecl y -> y | _ -> failwith "unreachable") struct_decls_filter in
  List.fold_left (fun acc dec -> (
    (typecheck_tdecl acc (fst dec.elt) (snd dec.elt) (dec));
    Tctxt.add_struct acc (fst dec.elt) (snd dec.elt)
  )) Tctxt.empty struct_decls

let create_function_ctxt (tc:Tctxt.t) (p:Ast.prog) : Tctxt.t =
  failwith "todo: create_function_ctxt"

let create_global_ctxt (tc:Tctxt.t) (p:Ast.prog) : Tctxt.t =
  failwith "todo: create_function_ctxt"


(* This function implements the |- prog and the H ; G |- prog 
   rules of the oat.pdf specification.   
*)
let typecheck_program (p:Ast.prog) : unit =
  let sc = create_struct_ctxt p in
  let fc = create_function_ctxt sc p in
  let tc = create_global_ctxt fc p in
  List.iter (fun p ->
    match p with
    | Gfdecl ({elt=f} as l) -> typecheck_fdecl tc f l
    | Gtdecl ({elt=(id, fs)} as l) -> typecheck_tdecl tc id fs l 
    | _ -> ()) p

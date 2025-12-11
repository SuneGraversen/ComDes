open Ll
open Datastructures

(* The lattice of symbolic constants ---------------------------------------- *)
module SymConst =
  struct
    type t = NonConst           (* Uid may take on multiple values at runtime *)
           | Const of int64     (* Uid will always evaluate to const i64 or i1 *)
           | UndefConst         (* Uid is not defined at the point *)

    let compare s t =
      match (s, t) with
      | (Const i, Const j) -> Int64.compare i j
      | (NonConst, NonConst) | (UndefConst, UndefConst) -> 0
      | (NonConst, _) | (_, UndefConst) -> 1
      | (UndefConst, _) | (_, NonConst) -> -1

    let to_string : t -> string = function
      | NonConst -> "NonConst"
      | Const i -> Printf.sprintf "Const (%LdL)" i
      | UndefConst -> "UndefConst"

    
  end

(* The analysis computes, at each program point, which UIDs in scope will evaluate 
   to integer constants *)
type fact = SymConst.t UidM.t



(* flow function across Ll instructions ------------------------------------- *)
(* - Uid of a binop or icmp with const arguments is constant-out
   - Uid of a binop or icmp with an UndefConst argument is UndefConst-out
   - Uid of a binop or icmp with an NonConst argument is NonConst-out
   - Uid of stores and void calls are UndefConst-out
   - Uid of all other instructions are NonConst-out
 *)
let insn_flow (u,i:uid * insn) (d:fact) : fact =
  (* Helper Func *)
  let get_val op =
    match op with
    | Const c -> SymConst.Const c
    | Id id -> 
        (match UidM.find_opt id d with
         | Some v -> v
         | None -> SymConst.UndefConst)
    | _ -> SymConst.NonConst
  in
  (* Helper Func *)
  let apply_op v1 v2 op_fn =
    match v1, v2 with
    | SymConst.Const c1, SymConst.Const c2 -> SymConst.Const (op_fn c1 c2)
    | SymConst.UndefConst, _ | _, SymConst.UndefConst -> SymConst.UndefConst
    | _ -> SymConst.NonConst
  in
  match i with
  | Binop (op, _, o1, o2) ->
      let math_fn =
        let open Int64 in
        match op with
        | Add -> add
        | Sub -> sub
        | Mul -> mul
        | Shl -> (fun x y -> shift_left x (to_int y))
        | Lshr -> (fun x y -> shift_right_logical x (to_int y))
        | Ashr -> (fun x y -> shift_right x (to_int y))
        | And -> logand
        | Or -> logor
        | Xor -> logxor
      in
      UidM.add u (apply_op (get_val o1) (get_val o2) math_fn) d
  | Icmp (cnd, _, o1, o2) ->
      let cmp_fn c1 c2 =
        let is_true =
          match cnd with
          | Eq -> Int64.equal c1 c2
          | Ne -> not (Int64.equal c1 c2)
          | Slt -> Int64.compare c1 c2 < 0
          | Sle -> Int64.compare c1 c2 <= 0
          | Sgt -> Int64.compare c1 c2 > 0
          | Sge -> Int64.compare c1 c2 >= 0
        in
        if is_true then 1L else 0L
      in
      UidM.add u (apply_op (get_val o1) (get_val o2) cmp_fn) d
  | Store _ | Call (Void, _, _) ->
      UidM.add u SymConst.UndefConst d
  | _ ->
      UidM.add u SymConst.NonConst d

(* The flow function across terminators is trivial: they never change const info *)
let terminator_flow (t:terminator) (d:fact) : fact = d

(* module for instantiating the generic framework --------------------------- *)
module Fact =
  struct
    type t = fact
    let forwards = true

    let insn_flow = insn_flow
    let terminator_flow = terminator_flow
    
    let normalize : fact -> fact = 
      UidM.filter (fun _ v -> v != SymConst.UndefConst)

    let compare (d:fact) (e:fact) : int  = 
      UidM.compare SymConst.compare (normalize d) (normalize e)

    let to_string : fact -> string =
      UidM.to_string (fun _ v -> SymConst.to_string v)

    (* The constprop analysis should take the meet over predecessors to compute the
       flow into a node. You may find the UidM.merge function useful *)
    let combine (ds:fact list) : fact =
      (* Helper for merge *)
      let merge_values v1 v2 =
        match v1, v2 with
        | SymConst.NonConst, _ | _, SymConst.NonConst -> SymConst.NonConst
        | SymConst.Const x, SymConst.Const y ->
            if x = y then SymConst.Const x else SymConst.NonConst
        | SymConst.UndefConst, _ | _, SymConst.UndefConst -> SymConst.UndefConst
      in
      (* Helper wrapping *)
      let merge_map_entries _ opt1 opt2 =
        match opt1, opt2 with
        | Some v1, Some v2 -> Some (merge_values v1 v2)
        | None, x | x, None -> x
      in
      match ds with
      | [] -> UidM.empty
      | head :: tail -> List.fold_left (UidM.merge merge_map_entries) head tail
  end

(* instantiate the general framework ---------------------------------------- *)
module Graph = Cfg.AsGraph (Fact)
module Solver = Solver.Make (Fact) (Graph)

(* expose a top-level analysis operation ------------------------------------ *)
let analyze (g:Cfg.t) : Graph.t =
  (* the analysis starts with every node set to bottom (the map of every uid 
     in the function to UndefConst *)
  let init l = UidM.empty in

  (* the flow into the entry node should indicate that any parameter to the
     function is not a constant *)
  let cp_in = List.fold_right 
    (fun (u,_) -> UidM.add u SymConst.NonConst)
    g.Cfg.args UidM.empty 
  in
  let fg = Graph.of_cfg init cp_in g in
  Solver.solve fg


(* run constant propagation on a cfg given analysis results ----------------- *)
(* HINT: your cp_block implementation will probably rely on several helper 
   functions.                                                                 *)
let run (cg:Graph.t) (cfg:Cfg.t) : Cfg.t =
  let open SymConst in
  

  let cp_block (l:Ll.lbl) (cfg:Cfg.t) : Cfg.t =
    let b = Cfg.block cfg l in
    let cb = Graph.uid_out cg l in

    let hFunc const_in op  : Ll.operand = 
      match op with 
      | Id id -> begin 
        match UidM.find id const_in with 
        | SymConst.Const c -> Const c
        | _ -> Id id end
      | _ -> op
    in
    let update_insn (id, insn:Ll.uid * Ll.insn) =
      let const_in = cb id in
      
      let insn = match insn with 
      | Binop (bop, ty, op1, op2) -> Binop (bop, ty, hFunc const_in op1, hFunc const_in op2)
      | Icmp (cnd, ty, op1, op2) -> Icmp (cnd, ty, hFunc const_in op1, hFunc const_in op2)
      | Call (ty, op, op_list) -> Call (ty, op, List.map (fun (ty, op) -> ty, hFunc const_in op) op_list)
      | Gep (ty, ptr, op_list) -> Gep (ty, ptr, List.map (hFunc const_in) op_list)
      | Store (ty, op1, op2) -> Store (ty, hFunc const_in op1, op2)
      | _ -> insn 
      in
      id, insn
    in
    let update_term (id, term) =
      let const_in = cb id in
      let term =
        match term with 
        | Ret (ty, Some op) -> Ret (ty, Some (hFunc const_in op))
        | Cbr (op, l1, l2) -> Cbr (hFunc const_in op, l1, l2) 
        | _ -> term
      in id, term
    in
    let updated_block:block = {insns=List.map update_insn b.insns; term=update_term b.term} in
    Cfg.add_block l updated_block cfg 
  in

  LblS.fold cp_block (Cfg.nodes cfg) cfg

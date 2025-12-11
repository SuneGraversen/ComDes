(** Alias Analysis *)

open Ll
open Datastructures

(* The lattice of abstract pointers ----------------------------------------- *)
module SymPtr =
  struct
    type t = MayAlias           (* uid names a pointer that may be aliased *)
           | Unique             (* uid is the unique name for a pointer *)
           | UndefAlias         (* uid is not in scope or not a pointer *)

    let compare : t -> t -> int = Pervasives.compare

    let to_string = function
      | MayAlias -> "MayAlias"
      | Unique -> "Unique"
      | UndefAlias -> "UndefAlias"

  end

(* The analysis computes, at each program point, which UIDs in scope are a unique name
   for a stack slot and which may have aliases *)
type fact = SymPtr.t UidM.t

(* flow function across Ll instructions ------------------------------------- *)
(* TASK: complete the flow function for alias analysis. 

   - After an alloca, the defined UID is the unique name for a stack slot
   - A pointer returned by a load, call, bitcast, or GEP may be aliased
   - A pointer passed as an argument to a call, bitcast, GEP, or store
     may be aliased
   - Other instructions do not define pointers

 *)
let insn_flow ((u,i):uid * insn) (d:fact) : fact =
  (* Helper Wrapper-Func for MayAlias*)
  let mark_alias id s = UidM.add id SymPtr.MayAlias s in

  match i with
  | Alloca _ ->
      UidM.add u SymPtr.Unique d
  | Load (Ptr (Ptr _), _) ->
      mark_alias u d
  | Load _ -> d
  | Bitcast (_, Id src, _)
  | Gep (_, Id src, _) ->
      d |> mark_alias u |> mark_alias src
  | Gep (_, Gid _, _) ->
      mark_alias u d
  | Store (Ptr _, Id src, _) ->
      mark_alias src d
  | Store (_, Id _, _) -> d

  | Call (ret_ty, _, args) ->
      let state_ret =
        match ret_ty with
        | Ptr _ -> mark_alias u d
        | _ -> d
      in
      let fold_args acc (arg_ty, arg_op) =
        match arg_ty, arg_op with
        | Ptr _, Id id -> mark_alias id acc
        | _ -> acc
      in
      List.fold_left fold_args state_ret args
  | _ ->
      UidM.add u SymPtr.UndefAlias d

(* The flow function across terminators is trivial: they never change alias info *)
let terminator_flow t (d:fact) : fact = d

(* module for instantiating the generic framework --------------------------- *)
module Fact =
  struct
    type t = fact
    let forwards = true

    let insn_flow = insn_flow
    let terminator_flow = terminator_flow
    
    (* UndefAlias is logically the same as not having a mapping in the fact. To
       compare dataflow facts, we first remove all of these *)
    let normalize : fact -> fact = 
      UidM.filter (fun _ v -> v != SymPtr.UndefAlias)

    let compare (d:fact) (e:fact) : int = 
      UidM.compare SymPtr.compare (normalize d) (normalize e)

    let to_string : fact -> string =
      UidM.to_string (fun _ v -> SymPtr.to_string v)

    (* TASK: complete the "combine" operation for alias analysis.

       The alias analysis should take the join over predecessors to compute the
       flow into a node. You may find the UidM.merge function useful.

       It may be useful to define a helper function that knows how to take the
       join of two SymPtr.t facts.
    *)
    let combine (ds:fact list) : fact =
      (* Helper Func for merge two symbolic pointers *)
      let merge_val _ v1 v2 =
        match v1, v2 with
        | Some SymPtr.MayAlias, _ | _, Some SymPtr.MayAlias -> Some SymPtr.MayAlias
        | Some SymPtr.Unique, Some SymPtr.Unique -> Some SymPtr.Unique
        | Some _, Some _ -> Some SymPtr.UndefAlias
        | None, x | x, None -> x
      in
      match ds with
      | [] -> UidM.empty
      | base :: rest -> List.fold_left (UidM.merge merge_val) base rest
  end

(* instantiate the general framework ---------------------------------------- *)
module Graph = Cfg.AsGraph (Fact)
module Solver = Solver.Make (Fact) (Graph)

(* expose a top-level analysis operation ------------------------------------ *)
let analyze (g:Cfg.t) : Graph.t =
  (* the analysis starts with every node set to bottom (the map of every uid 
     in the function to UndefAlias *)
  let init l = UidM.empty in

  (* the flow into the entry node should indicate that any pointer parameter 
     to the function may be aliased *)
  let alias_in = 
    List.fold_right 
      (fun (u,t) -> match t with
                    | Ptr _ -> UidM.add u SymPtr.MayAlias
                    | _ -> fun m -> m) 
      g.Cfg.args UidM.empty 
  in
  let fg = Graph.of_cfg init alias_in g in
  Solver.solve fg


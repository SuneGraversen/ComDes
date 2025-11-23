open Assert
open Typechecker
(* These tests are provided by you -- they will be graded manually *)

(* You should also add additional test cases here to help you   *)
(* debug your program.                                          *)

let provided_tests : suite = [
  Test ("(stud); subtyping tests", [
    ("int subtyp int", assert_eqf (fun () -> subtype Tctxt.empty Ast.TInt Ast.TInt) true);
    ("bool subtyp bool", assert_eqf (fun () -> subtype Tctxt.empty Ast.TBool Ast.TBool) true);
    ("int not subtyp bool", assert_eqf (fun () -> subtype Tctxt.empty Ast.TInt Ast.TBool) false);
    ("bool not subtyp int", assert_eqf (fun () -> subtype Tctxt.empty Ast.TBool Ast.TInt) false);
    ("struct subtyping", 
      assert_eqf (fun () -> let c = Tctxt.empty in
      let c = Tctxt.add_struct c "Point" [ { fieldName = "x"; ftyp = Ast.TInt };
                                           { fieldName = "y"; ftyp = Ast.TInt } ] in
      let c = Tctxt.add_struct c "ColoredPoint" [ { fieldName = "x"; ftyp = Ast.TInt };
                                                  { fieldName = "y"; ftyp = Ast.TInt };
                                                  { fieldName = "color"; ftyp = Ast.TInt } ] in
      subtype c (TRef (Ast.RStruct "ColoredPoint")) (TRef (Ast.RStruct "Point"))) true);
    ("struct not subtyping", 
      assert_eqf (fun () -> let c = Tctxt.empty in
      let c = Tctxt.add_struct c "Point" [ { fieldName = "x"; ftyp = Ast.TInt };
                                           { fieldName = "y"; ftyp = Ast.TInt } ] in
      let c = Tctxt.add_struct c "ColoredPoint" [ { fieldName = "x"; ftyp = Ast.TInt };
                                                  { fieldName = "y"; ftyp = Ast.TInt };
                                                  { fieldName = "color"; ftyp = Ast.TInt } ] in
      subtype c (TRef (Ast.RStruct "Point")) (TRef (Ast.RStruct "ColoredPoint"))) false);
    ("check arr constant 3 ints", assert_eqf (fun () -> 
      typecheck_exp Tctxt.empty 
        (Ast.no_loc (Ast.CArr (TInt, [Ast.no_loc (Ast.CInt 1L); Ast.no_loc (Ast.CInt 2L); Ast.no_loc (Ast.CInt 3L)])))) (TRef (Ast.RArray TInt)));
  ])
] 

let more_typecheck_tests : suite = [
  Test ("(stud); typecheck_exp tests", [
    ("int literal", assert_eqf (fun () -> typecheck_exp Tctxt.empty (Ast.no_loc (Ast.CInt 42L))) Ast.TInt);
    ("bool literal", assert_eqf (fun () -> typecheck_exp Tctxt.empty (Ast.no_loc (Ast.CBool true))) Ast.TBool);
    ("string literal", assert_eqf (fun () -> typecheck_exp Tctxt.empty (Ast.no_loc (Ast.CStr "hi"))) (Ast.TRef Ast.RString));
    ("null struct typed", assert_eqf (fun () -> let c = Tctxt.empty in
      let c = Tctxt.add_struct c "Point" [ { Ast.fieldName = "x"; ftyp = Ast.TInt }; { Ast.fieldName = "y"; ftyp = Ast.TInt } ] in
      typecheck_exp c (Ast.no_loc (Ast.CNull (Ast.RStruct "Point")))) (Ast.TNullRef (Ast.RStruct "Point")));
    ("local id lookup", assert_eqf (fun () -> let c = Tctxt.add_local Tctxt.empty "x" Ast.TInt in typecheck_exp c (Ast.no_loc (Ast.Id "x"))) Ast.TInt);
    ("global id lookup", assert_eqf (fun () -> let c = Tctxt.add_global Tctxt.empty "g" Ast.TBool in typecheck_exp c (Ast.no_loc (Ast.Id "g"))) Ast.TBool);
    ("array of strings", assert_eqf (fun () -> typecheck_exp Tctxt.empty (Ast.no_loc (Ast.CArr (Ast.TRef Ast.RString, [Ast.no_loc (Ast.CStr "a"); Ast.no_loc (Ast.CStr "b")])))) (Ast.TRef (Ast.RArray (Ast.TRef Ast.RString))));
    ("new array", assert_eqf (fun () -> typecheck_exp Tctxt.empty (Ast.no_loc (Ast.NewArr (Ast.TInt, Ast.no_loc (Ast.CInt 3L), "i", Ast.no_loc (Ast.CInt 0L))))) (Ast.TRef (Ast.RArray Ast.TInt)));
    ("index array", assert_eqf (fun () -> let arr = Ast.no_loc (Ast.CArr (Ast.TInt, [Ast.no_loc (Ast.CInt 1L); Ast.no_loc (Ast.CInt 2L)])) in typecheck_exp Tctxt.empty (Ast.no_loc (Ast.Index (arr, Ast.no_loc (Ast.CInt 0L))))) Ast.TInt);
    ("length of array", assert_eqf (fun () -> let arr = Ast.no_loc (Ast.CArr (Ast.TInt, [Ast.no_loc (Ast.CInt 1L)])) in typecheck_exp Tctxt.empty (Ast.no_loc (Ast.Length arr))) Ast.TInt);
    ("struct literal unordered fields", assert_eqf (fun () -> let c = Tctxt.add_struct Tctxt.empty "Point" [ { Ast.fieldName = "x"; ftyp = Ast.TInt }; { Ast.fieldName = "y"; ftyp = Ast.TInt } ] in
      typecheck_exp c (Ast.no_loc (Ast.CStruct ("Point", [("y", Ast.no_loc (Ast.CInt 2L)); ("x", Ast.no_loc (Ast.CInt 1L))])))) (Ast.TRef (Ast.RStruct "Point")));
    ("projection field", assert_eqf (fun () -> let c = Tctxt.add_struct Tctxt.empty "Point" [ { Ast.fieldName = "x"; ftyp = Ast.TInt }; { Ast.fieldName = "y"; ftyp = Ast.TInt } ] in
      typecheck_exp c (Ast.no_loc (Ast.Proj (Ast.no_loc (Ast.CStruct ("Point", [("x", Ast.no_loc (Ast.CInt 3L)); ("y", Ast.no_loc (Ast.CInt 4L))])), "x")))) Ast.TInt);
    ("call function returning int", assert_eqf (fun () -> let c = Tctxt.add_global Tctxt.empty "f" (Ast.TRef (Ast.RFun ([Ast.TInt], Ast.RetVal Ast.TInt))) in
      typecheck_exp c (Ast.no_loc (Ast.Call (Ast.no_loc (Ast.Id "f"), [Ast.no_loc (Ast.CInt 7L)])))) Ast.TInt);
    ("binary add", assert_eqf (fun () -> typecheck_exp Tctxt.empty (Ast.no_loc (Ast.Bop (Ast.Add, Ast.no_loc (Ast.CInt 1L), Ast.no_loc (Ast.CInt 2L))))) Ast.TInt);
    ("equality on ints", assert_eqf (fun () -> typecheck_exp Tctxt.empty (Ast.no_loc (Ast.Bop (Ast.Eq, Ast.no_loc (Ast.CInt 1L), Ast.no_loc (Ast.CInt 2L))))) Ast.TBool);
    ("unary neg", assert_eqf (fun () -> typecheck_exp Tctxt.empty (Ast.no_loc (Ast.Uop (Ast.Neg, Ast.no_loc (Ast.CInt 5L))))) Ast.TInt);
    ("unary lognot", assert_eqf (fun () -> typecheck_exp Tctxt.empty (Ast.no_loc (Ast.Uop (Ast.Lognot, Ast.no_loc (Ast.CBool false))))) Ast.TBool);
  ])
]

let ctxt_building_tests : suite = [
  Test ("(stud); ctxt building tests", [
    ("create_struct_ctxt adds structs", assert_eqf (fun () ->
        let prog = [
          Ast.Gtdecl (Ast.no_loc ("Point", [ { Ast.fieldName = "x"; ftyp = Ast.TInt }; { Ast.fieldName = "y"; ftyp = Ast.TInt } ]));
          Ast.Gtdecl (Ast.no_loc ("ColoredPoint", [ { Ast.fieldName = "x"; ftyp = Ast.TInt }; { Ast.fieldName = "y"; ftyp = Ast.TInt }; { Ast.fieldName = "color"; ftyp = Ast.TInt } ]))
        ] in
        let sc = create_struct_ctxt prog in
        Typechecker.subtype sc (Ast.TRef (Ast.RStruct "ColoredPoint")) (Ast.TRef (Ast.RStruct "Point"))
      ) true);

    ("create_function_ctxt registers function types", assert_eqf (fun () ->
        let f : Ast.fdecl = { Ast.frtyp = Ast.RetVal Ast.TInt; Ast.fname = "f"; Ast.args = [(Ast.TInt, "a")]; Ast.body = [] } in
        let prog = [ Ast.Gfdecl (Ast.no_loc f) ] in
        let sc = create_struct_ctxt [] in
        let fc = create_function_ctxt sc prog in
        Tctxt.lookup_option "f" fc
      ) (Some (Ast.TRef (Ast.RFun ([Ast.TInt], Ast.RetVal Ast.TInt)))));

    ("create_global_ctxt registers globals with inferred types", assert_eqf (fun () ->
        let gv : Ast.gdecl = { Ast.name = "g"; Ast.init = Ast.no_loc (Ast.CInt 10L) } in
        let prog = [ Ast.Gvdecl (Ast.no_loc gv) ] in
        let sc = create_struct_ctxt [] in
        let fc = create_function_ctxt sc [] in
        let tc = create_global_ctxt fc prog in
        Tctxt.lookup_option "g" tc
      ) (Some Ast.TInt));
  ])
]
(* append our tests to the provided tests so the harness runs them *)
let provided_tests = provided_tests @ more_typecheck_tests @ ctxt_building_tests
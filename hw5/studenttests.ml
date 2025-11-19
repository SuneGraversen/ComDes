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
  ])
] 

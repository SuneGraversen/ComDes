%{
open Ast

let loc (startpos:Lexing.position) (endpos:Lexing.position) (elt:'a) : 'a node =
  { elt ; loc=Range.mk_lex_range startpos endpos }

%}

/* Declare your tokens here. */
%token EOF
%token <int64>  INT
%token NULL
%token <string> STRING
%token <string> IDENT

%token TINT     /* int */
%token TVOID    /* void */
%token TSTRING  /* string */
%token IF       /* if */
%token ELSE     /* else */
%token WHILE    /* while */
%token RETURN   /* return */
%token VAR      /* var */
%token SEMI     /* ; */
%token COMMA    /* , */
%token LBRACE   /* { */
%token RBRACE   /* } */
%token PLUS     /* + */
%token DASH     /* - */
%token STAR     /* * */
%token EQEQ     /* == */
%token EQ       /* = */
%token LPAREN   /* ( */
%token RPAREN   /* ) */
%token LBRACKET /* [ */
%token RBRACKET /* ] */
%token TILDE    /* ~ */
%token BANG     /* ! */
%token GLOBAL   /* global */
/* new tokens:*/
%token NEW      /* new */
%token FOR      /* for */
%token BOOL    /* bool */
%token LSHIFT   /* << */
%token RSHIFT   /* >> */
%token RSHIFTARTH/* >>> */
%token LESS     /* < */
%token LESSEQ   /* <= */
%token GREATER  /* > */
%token GREATEREQ/* >= */
%token NOTEQ    /* != */
%token LOGICAND /* & */
%token LOGICOR  /* | */
%token BITAND   /* [&] */
%token BITOR    /* [|] */
%token TTRUE    /* true */
%token TFALSE   /* false */

%left BITOR
%left BITAND
%left LOGICOR
%left LOGICAND
%left EQEQ NOTEQ
%left LESS LESSEQ GREATER GREATEREQ
%left LSHIFT RSHIFT RSHIFTARTH
%left PLUS DASH
%left STAR
%nonassoc BANG
%nonassoc TILDE
%nonassoc LBRACKET
%nonassoc LPAREN

/* ---------------------------------------------------------------------- */

%start prog
%start exp_top
%start stmt_top
%type <Ast.exp Ast.node> exp_top
%type <Ast.stmt Ast.node> stmt_top

%type <Ast.prog> prog
%type <Ast.exp Ast.node> exp
%type <Ast.stmt Ast.node> stmt
%type <Ast.block> block
%type <Ast.ty> ty
%%

exp_top:
  | e=exp EOF { e }

stmt_top:
  | s=stmt EOF { s }

prog:
  | p=list(decl) EOF  { p }

decl:
  | GLOBAL name=IDENT EQ init=gexp SEMI
    { Gvdecl (loc $startpos $endpos { name; init }) }
  | frtyp=ret_ty fname=IDENT LPAREN args=arglist RPAREN body=block
    { Gfdecl (loc $startpos $endpos { frtyp; fname; args; body }) }

arglist:
  | l=separated_list(COMMA, pair(ty,IDENT)) { l }
    
ty:
  | TINT   { TInt }
  | BOOL  { TBool }
  | r=rtyp { TRef r } 

%inline ret_ty:
  | TVOID  { RetVoid }
  | t=ty   { RetVal t }

%inline rtyp:
  | TSTRING { RString }
  | t=ty LBRACKET RBRACKET { RArray t }

%inline boolty:
  | TTRUE  { true }
  | TFALSE { false }

%inline bop:
  | PLUS   { Add }
  | DASH   { Sub }
  | STAR   { Mul }
  | EQEQ   { Eq }
  | LSHIFT { Shl }
  | RSHIFT { Shr }
  | RSHIFTARTH { Sar }
  | LESS   { Lt }
  | LESSEQ { Lte }
  | GREATER { Gt }
  | GREATEREQ { Gte }
  | NOTEQ  { Neq }
  | LOGICAND { And }
  | LOGICOR  { Or }
  | BITAND   { IAnd }
  | BITOR    { IOr }

%inline uop:
  | DASH  { Neg }
  | BANG  { Lognot }
  | TILDE { Bitnot }

%inline pre_dynamic:
  | NEW t=ty LBRACKET { t }

gexp:
  | t=rtyp NULL  { loc $startpos $endpos @@ CNull t }
  | i=INT      { loc $startpos $endpos @@ CInt i }
  | s=STRING   { loc $startpos $endpos @@ CStr s }
  | b=boolty  { loc $startpos $endpos @@ CBool b }
  | t=pre_dynamic RBRACKET LBRACE exps=separated_list(COMMA, gexp) RBRACE
    { loc $startpos $endpos @@ CArr (t, exps) }

lhs:  
  | id=IDENT            { loc $startpos $endpos @@ Id id }
  | e=exp LBRACKET i=exp RBRACKET
                        { loc $startpos $endpos @@ Index (e, i) }


exp:
  | i=INT               { loc $startpos $endpos @@ CInt i }
  | s=STRING            { loc $startpos $endpos @@ CStr s }
  | t=rtyp NULL           { loc $startpos $endpos @@ CNull t }
  | t=boolty {           loc $startpos $endpos @@ CBool t }
  | t=pre_dynamic e=exp RBRACKET
    { loc $startpos $endpos @@ NewArr (t, e) }
  | t=pre_dynamic RBRACKET LBRACE exps=separated_list(COMMA, exp) RBRACE
    { 
      loc $startpos $endpos @@ CArr (t, exps)
    }
  | e1=exp b=bop e2=exp { loc $startpos $endpos @@ Bop (b, e1, e2) }
  | u=uop e=exp         { loc $startpos $endpos @@ Uop (u, e) }
  | id=IDENT            { loc $startpos $endpos @@ Id id }
  | e=exp LBRACKET i=exp RBRACKET
                        { loc $startpos $endpos @@ Index (e, i) }
  | e=exp LPAREN es=separated_list(COMMA, exp) RPAREN
                        { loc $startpos $endpos @@ Call (e,es) }
  | LPAREN e=exp RPAREN { e } 

vdecl:
  | VAR id=IDENT EQ init=exp { (id, init) }

vdecls:
  | l=separated_list(COMMA, vdecl) { l }

%inline optional_exp:
  | SEMI e=exp {Some e}
  | SEMI {None}

%inline optional_stmt:
  | SEMI s=stmt {Some s}
  | SEMI {None}


stmt: 
  | d=vdecl SEMI        { loc $startpos $endpos @@ Decl(d) }
  | p=lhs EQ e=exp SEMI { loc $startpos $endpos @@ Assn(p,e) }
  | e=exp LPAREN es=separated_list(COMMA, exp) RPAREN SEMI
                        { loc $startpos $endpos @@ SCall (e, es) }
  | ifs=if_stmt         { ifs }
  | RETURN SEMI         { loc $startpos $endpos @@ Ret(None) }
  | RETURN e=exp SEMI   { loc $startpos $endpos @@ Ret(Some e) }
  | WHILE LPAREN e=exp RPAREN b=block  
                        { loc $startpos $endpos @@ While(e, b) } 
  | FOR LPAREN d=vdecls e=optional_exp s=optional_stmt RPAREN b=block
                        { loc $startpos $endpos @@ For(d, e, s, b) }

block:
  | LBRACE stmts=list(stmt) RBRACE { stmts }

if_stmt:
  | IF LPAREN e=exp RPAREN b1=block b2=else_stmt
    { loc $startpos $endpos @@ If(e,b1,b2) }

else_stmt:
  | (* empty *)       { [] }
  | ELSE b=block      { b }
  | ELSE ifs=if_stmt  { [ ifs ] }

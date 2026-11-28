import LemmaScriptValidate.Sim

/-!
# LemmaScriptValidate.TSCore

Deep-embedded AST and executable operational semantics for the core imperative
TypeScript subset validated by `lemmascript-validate`.

Includes `@[simp]` expression-evaluation lemmas so automated tactics can
evaluate nested expressions cleanly without unfolding internal `match`es.
-/

namespace LemmaScriptValidate.TS

inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | arr (xs : Array Int)
  deriving Repr, DecidableEq

abbrev Env := List (String × Val)

namespace Env

def get? (env : Env) (x : String) : Option Val :=
  match env with
  | [] => none
  | (k, v) :: rest => if k == x then some v else get? rest x

def has (env : Env) (x : String) : Bool :=
  (get? env x).isSome

def set (env : Env) (x : String) (v : Val) : Env :=
  (x, v) :: env

@[simp] theorem get?_set (env : Env) (x y : String) (v : Val) :
    get? (set env x v) y = if x == y then some v else get? env y := rfl

@[simp] theorem get?_set_self (env : Env) (x : String) (v : Val) :
    get? (set env x v) x = some v := by
  simp [set, get?]

@[simp] theorem has_of_get?_some {env : Env} {x : String} {v : Val}
    (h : env.get? x = some v) : env.has x = true := by
  simp [has, h]

end Env

inductive BinOp where
  | add | sub | mul | floorDiv
  | eq | neq | lt | le | gt | ge
  | and | or
  deriving Repr, DecidableEq

inductive UnOp where
  | neg | not
  deriving Repr, DecidableEq

inductive Expr where
  | var (name : String)
  | intLit (n : Int)
  | boolLit (b : Bool)
  | binop (op : BinOp) (lhs rhs : Expr)
  | unop (op : UnOp) (e : Expr)
  | arrLen (arr : Expr)
  | arrIdx (arr idx : Expr)
  deriving Repr, DecidableEq

inductive Stmt where
  | skip
  | letDecl (name : String) (init : Expr)
  | assign (name : String) (rhs : Expr)
  | seq (s1 s2 : Stmt)
  | ite (cond : Expr) (thn els : Stmt)
  | whileLoop (cond : Expr) (body : Stmt)
  | breakStmt
  | ret (e : Expr)
  deriving Repr, DecidableEq

inductive ExecRes where
  | cont (env : Env)
  | brk (env : Env)
  | ret (v : Val) (env : Env)
  | fail
  deriving Repr, DecidableEq

def evalExpr (env : Env) : Expr → Option Val
  | .var x => env.get? x
  | .intLit n => some (.int n)
  | .boolLit b => some (.bool b)
  | .unop op e =>
    match op, evalExpr env e with
    | .neg, some (.int n) => some (.int (-n))
    | .not, some (.bool b) => some (.bool (!b))
    | _, _ => none
  | .binop .and lhs rhs =>
    match evalExpr env lhs with
    | some (.bool false) => some (.bool false)
    | some (.bool true) =>
      match evalExpr env rhs with
      | some (.bool b) => some (.bool b)
      | _ => none
    | _ => none
  | .binop .or lhs rhs =>
    match evalExpr env lhs with
    | some (.bool true) => some (.bool true)
    | some (.bool false) =>
      match evalExpr env rhs with
      | some (.bool b) => some (.bool b)
      | _ => none
    | _ => none
  | .binop op lhs rhs =>
    match op, evalExpr env lhs, evalExpr env rhs with
    | .add, some (.int a), some (.int b) => some (.int (a + b))
    | .sub, some (.int a), some (.int b) => some (.int (a - b))
    | .mul, some (.int a), some (.int b) => some (.int (a * b))
    | .floorDiv, some (.int a), some (.int b) =>
      if b == 0 then none else some (.int (Int.fdiv a b))
    | .eq, some (.int a), some (.int b) => some (.bool (decide (a = b)))
    | .eq, some (.bool a), some (.bool b) => some (.bool (decide (a = b)))
    | .neq, some (.int a), some (.int b) => some (.bool (decide (a ≠ b)))
    | .neq, some (.bool a), some (.bool b) => some (.bool (decide (a ≠ b)))
    | .lt, some (.int a), some (.int b) => some (.bool (decide (a < b)))
    | .le, some (.int a), some (.int b) => some (.bool (decide (a ≤ b)))
    | .gt, some (.int a), some (.int b) => some (.bool (decide (a > b)))
    | .ge, some (.int a), some (.int b) => some (.bool (decide (a ≥ b)))
    | _, _, _ => none
  | .arrLen e =>
    match evalExpr env e with
    | some (.arr xs) => some (.int xs.size)
    | _ => none
  | .arrIdx arrE idxE =>
    match evalExpr env arrE, evalExpr env idxE with
    | some (.arr xs), some (.int i) =>
      if h : 0 ≤ i ∧ i.toNat < xs.size then
        some (.int xs[i.toNat])
      else
        none
    | _, _ => none

/-! ## Compositional expression evaluation lemmas (for tactic automation) -/

@[simp] theorem evalExpr_var (env : Env) (x : String) :
    evalExpr env (.var x) = env.get? x := rfl

@[simp] theorem evalExpr_intLit (env : Env) (n : Int) :
    evalExpr env (.intLit n) = some (.int n) := rfl

@[simp] theorem evalExpr_boolLit (env : Env) (b : Bool) :
    evalExpr env (.boolLit b) = some (.bool b) := rfl

theorem evalExpr_add {env : Env} {e1 e2 : Expr} {a b : Int}
    (h1 : evalExpr env e1 = some (.int a)) (h2 : evalExpr env e2 = some (.int b)) :
    evalExpr env (.binop .add e1 e2) = some (.int (a + b)) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_sub {env : Env} {e1 e2 : Expr} {a b : Int}
    (h1 : evalExpr env e1 = some (.int a)) (h2 : evalExpr env e2 = some (.int b)) :
    evalExpr env (.binop .sub e1 e2) = some (.int (a - b)) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_mul {env : Env} {e1 e2 : Expr} {a b : Int}
    (h1 : evalExpr env e1 = some (.int a)) (h2 : evalExpr env e2 = some (.int b)) :
    evalExpr env (.binop .mul e1 e2) = some (.int (a * b)) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_floorDiv_pos {env : Env} {e1 e2 : Expr} {a b : Int}
    (h1 : evalExpr env e1 = some (.int a)) (h2 : evalExpr env e2 = some (.int b))
    (hb : 0 < b) :
    evalExpr env (.binop .floorDiv e1 e2) = some (.int (a / b)) := by
  have hne : (b == 0) = false := beq_false_of_ne (by omega)
  have hfdiv : Int.fdiv a b = a / b := Int.fdiv_eq_ediv_of_nonneg a (Int.le_of_lt hb)
  simp [evalExpr, h1, h2, hne, hfdiv]

theorem evalExpr_eq_int {env : Env} {e1 e2 : Expr} {a b : Int}
    (h1 : evalExpr env e1 = some (.int a)) (h2 : evalExpr env e2 = some (.int b)) :
    evalExpr env (.binop .eq e1 e2) = some (.bool (decide (a = b))) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_neq_int {env : Env} {e1 e2 : Expr} {a b : Int}
    (h1 : evalExpr env e1 = some (.int a)) (h2 : evalExpr env e2 = some (.int b)) :
    evalExpr env (.binop .neq e1 e2) = some (.bool (decide (a ≠ b))) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_lt_int {env : Env} {e1 e2 : Expr} {a b : Int}
    (h1 : evalExpr env e1 = some (.int a)) (h2 : evalExpr env e2 = some (.int b)) :
    evalExpr env (.binop .lt e1 e2) = some (.bool (decide (a < b))) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_le_int {env : Env} {e1 e2 : Expr} {a b : Int}
    (h1 : evalExpr env e1 = some (.int a)) (h2 : evalExpr env e2 = some (.int b)) :
    evalExpr env (.binop .le e1 e2) = some (.bool (decide (a ≤ b))) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_gt_int {env : Env} {e1 e2 : Expr} {a b : Int}
    (h1 : evalExpr env e1 = some (.int a)) (h2 : evalExpr env e2 = some (.int b)) :
    evalExpr env (.binop .gt e1 e2) = some (.bool (decide (a > b))) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_ge_int {env : Env} {e1 e2 : Expr} {a b : Int}
    (h1 : evalExpr env e1 = some (.int a)) (h2 : evalExpr env e2 = some (.int b)) :
    evalExpr env (.binop .ge e1 e2) = some (.bool (decide (a ≥ b))) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_arrLen {env : Env} {e : Expr} {xs : Array Int}
    (h : evalExpr env e = some (.arr xs)) :
    evalExpr env (.arrLen e) = some (.int xs.size) := by
  simp [evalExpr, h]

theorem evalExpr_arrIdx_int {env : Env} {arrE idxE : Expr} {xs : Array Int} {i : Int}
    (ha : evalExpr env arrE = some (.arr xs))
    (hi : evalExpr env idxE = some (.int i))
    (hlo : 0 ≤ i) (hhi : i.toNat < xs.size) :
    evalExpr env (.arrIdx arrE idxE) = some (.int xs[i.toNat]!) := by
  have hpos : xs[i.toNat]! = xs[i.toNat] := getElem!_pos xs i.toNat hhi
  rw [hpos]
  simp [evalExpr, ha, hi, hlo, hhi]

theorem evalExpr_arrIdx_nat {env : Env} {arrE idxE : Expr} {xs : Array Int} {i : Nat}
    (ha : evalExpr env arrE = some (.arr xs))
    (hi : evalExpr env idxE = some (.int ↑i))
    (hlt : i < xs.size) :
    evalExpr env (.arrIdx arrE idxE) = some (.int xs[i]!) := by
  have h := evalExpr_arrIdx_int ha hi (Int.natCast_nonneg i) (by simpa using hlt)
  simpa using h

theorem evalExpr_intLit_nat (env : Env) (n : Nat) :
    evalExpr env (.intLit ↑n) = some (.int ↑n) := rfl

theorem evalExpr_add_nat {env : Env} {e1 e2 : Expr} {a b : Nat}
    (h1 : evalExpr env e1 = some (.int ↑a)) (h2 : evalExpr env e2 = some (.int ↑b)) :
    evalExpr env (.binop .add e1 e2) = some (.int ↑(a + b)) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_lt_nat {env : Env} {e1 e2 : Expr} {a b : Nat}
    (h1 : evalExpr env e1 = some (.int ↑a)) (h2 : evalExpr env e2 = some (.int ↑b)) :
    evalExpr env (.binop .lt e1 e2) = some (.bool (decide (a < b))) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_le_nat {env : Env} {e1 e2 : Expr} {a b : Nat}
    (h1 : evalExpr env e1 = some (.int ↑a)) (h2 : evalExpr env e2 = some (.int ↑b)) :
    evalExpr env (.binop .le e1 e2) = some (.bool (decide (a ≤ b))) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_gt_nat {env : Env} {e1 e2 : Expr} {a b : Nat}
    (h1 : evalExpr env e1 = some (.int ↑a)) (h2 : evalExpr env e2 = some (.int ↑b)) :
    evalExpr env (.binop .gt e1 e2) = some (.bool (decide (a > b))) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_ge_nat {env : Env} {e1 e2 : Expr} {a b : Nat}
    (h1 : evalExpr env e1 = some (.int ↑a)) (h2 : evalExpr env e2 = some (.int ↑b)) :
    evalExpr env (.binop .ge e1 e2) = some (.bool (decide (a ≥ b))) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_eq_nat {env : Env} {e1 e2 : Expr} {a b : Nat}
    (h1 : evalExpr env e1 = some (.int ↑a)) (h2 : evalExpr env e2 = some (.int ↑b)) :
    evalExpr env (.binop .eq e1 e2) = some (.bool (decide (a = b))) := by
  simp [evalExpr, h1, h2, Int.ofNat_inj]

theorem evalExpr_eq_bool {env : Env} {e1 e2 : Expr} {a b : Bool}
    (h1 : evalExpr env e1 = some (.bool a)) (h2 : evalExpr env e2 = some (.bool b)) :
    evalExpr env (.binop .eq e1 e2) = some (.bool (decide (a = b))) := by
  simp [evalExpr, h1, h2]

/-- Fuel-indexed executable big-step evaluator for `TSCore` statements. -/
def evalStmt : Nat → Stmt → Env → Option ExecRes
  | 0, _, _ => none
  | _ + 1, .skip, env => some (.cont env)
  | _ + 1, .breakStmt, env => some (.brk env)
  | _ + 1, .letDecl x e, env =>
    match evalExpr env e with
    | some v => some (.cont (env.set x v))
    | none => some .fail
  | _ + 1, .assign x e, env =>
    if env.has x then
      match evalExpr env e with
      | some v => some (.cont (env.set x v))
      | none => some .fail
    else
      some .fail
  | _ + 1, .ret e, env =>
    match evalExpr env e with
    | some v => some (.ret v env)
    | none => some .fail
  | fuel + 1, .seq s1 s2, env =>
    match evalStmt fuel s1 env with
    | none => none
    | some (.cont env') => evalStmt fuel s2 env'
    | some (.brk env') => some (.brk env')
    | some (.ret v env') => some (.ret v env')
    | some .fail => some .fail
  | fuel + 1, .ite c thn els, env =>
    match evalExpr env c with
    | some (.bool true) => evalStmt fuel thn env
    | some (.bool false) => evalStmt fuel els env
    | _ => some .fail
  | fuel + 1, .whileLoop c body, env =>
    match evalExpr env c with
    | some (.bool false) => some (.cont env)
    | some (.bool true) =>
      match evalStmt fuel body env with
      | none => none
      | some (.cont env') => evalStmt fuel (.whileLoop c body) env'
      | some (.brk env') => some (.cont env')
      | some (.ret v env') => some (.ret v env')
      | some .fail => some .fail
    | _ => some .fail

def StmtEval (s : Stmt) (env : Env) (r : ExecRes) : Prop :=
  ∃ fuel, evalStmt fuel s env = some r

def StmtCont (s : Stmt) (env env' : Env) : Prop :=
  StmtEval s env (.cont env')

def StmtBrk (s : Stmt) (env env' : Env) : Prop :=
  StmtEval s env (.brk env')

def StmtFail (s : Stmt) (env : Env) : Prop :=
  StmtEval s env .fail

def FuncRet (body : Stmt) (env : Env) (v : Val) : Prop :=
  ∃ env', StmtEval body env (.ret v env')

def FuncFail (body : Stmt) (env : Env) : Prop :=
  StmtEval body env .fail ∨
  (∃ env', StmtEval body env (.cont env')) ∨
  (∃ env', StmtEval body env (.brk env'))

/-- Continuing statement simulation (`cont` / `fail`). -/
abbrev tsStmtSim {σ₁ σ₂ : Type _}
    (R_in : Env → σ₁ → Prop) (R_out : Env → σ₂ → Prop)
    (s : Stmt) (target : σ₁ → Option σ₂) : Prop :=
  Sim R_in R_out (StmtCont s) (StmtFail s) target

/-- Loop-body statement simulation (`cont` → `yield`, `brk` → `done`, `fail` → `none`). -/
abbrev tsLoopBodySim {σ₁ σ₂ : Type}
    (R_in : Env → σ₁ → Prop)
    (R_yield : Env → σ₂ → Prop)
    (R_done : Env → σ₂ → Prop)
    (s : Stmt) (target : σ₁ → Option (ForInStep σ₂)) : Prop :=
  Sim R_in (LoopStepRel R_yield R_done) (LoopStepSucc (StmtCont s) (StmtBrk s)) (StmtFail s) target

/-- Function body simulation (`ret` / `FuncFail`). -/
abbrev tsFuncSim {σ₁ σ₂ : Type _}
    (R_in : Env → σ₁ → Prop) (R_out : Val → σ₂ → Prop)
    (body : Stmt) (target : σ₁ → Option σ₂) : Prop :=
  Sim R_in R_out (FuncRet body) (FuncFail body) target

end LemmaScriptValidate.TS

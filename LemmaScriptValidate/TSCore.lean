import LemmaScriptValidate.Sim
import LemmaScriptValidate.Nullish

/-!
# LemmaScriptValidate.TSCore

Deep-embedded AST and executable operational semantics for the core imperative
TypeScript subset validated by `lemmascript-validate`, including:
- Reference heap (`State := Env × Heap`, `Val.arrRef`) for mutable arrays & aliasing,
- Three-valued nullish semantics (`Val.null`, `Val.undefined`, `??`, strict `===`/`!==`),
- Control flow (`if`/`else`, `while`, C-style `for` with `continue`, `for..of`, `break`, early `return`),
- Arithmetic including JS `%` (`Int.tmod`) and `Math.floor(a / b)` (`Int.fdiv`).
-/

namespace LemmaScriptValidate.TS

inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | null
  | undefined
  | arrRef (loc : Nat)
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

abbrev Heap := Array (Array Int)

structure State where
  env : Env
  heap : Heap := #[]
  deriving Repr, DecidableEq

namespace State

def setEnv (st : State) (x : String) (v : Val) : State :=
  { st with env := st.env.set x v }

def setArr (st : State) (loc : Nat) (xs : Array Int) : State :=
  { st with heap := st.heap.set! loc xs }

@[simp] theorem setEnv_env (st : State) (x : String) (v : Val) :
    (st.setEnv x v).env = st.env.set x v := rfl

@[simp] theorem setEnv_heap (st : State) (x : String) (v : Val) :
    (st.setEnv x v).heap = st.heap := rfl

@[simp] theorem setArr_env (st : State) (loc : Nat) (xs : Array Int) :
    (st.setArr loc xs).env = st.env := rfl

@[simp] theorem setArr_heap_size (st : State) (loc : Nat) (xs : Array Int) :
    (st.setArr loc xs).heap.size = st.heap.size := by
  simp [setArr, Array.set!_eq_setIfInBounds]

theorem setArr_heap_getElem?_self {st : State} {loc : Nat} {xs : Array Int}
    (h : loc < st.heap.size) :
    (st.setArr loc xs).heap[loc]? = some xs := by
  simp [setArr, Array.set!_eq_setIfInBounds, h]

theorem setArr_heap_getElem?_self_of_some {st : State} {loc : Nat} {old xs : Array Int}
    (h : st.heap[loc]? = some old) :
    (st.setArr loc xs).heap[loc]? = some xs := by
  have hlt : loc < st.heap.size := by
    by_cases h' : loc < st.heap.size
    · exact h'
    · have hge : st.heap.size ≤ loc := Nat.le_of_not_lt h'
      rw [Array.getElem?_eq_none hge] at h
      cases h
  exact setArr_heap_getElem?_self hlt

theorem setArr_heap_getElem?_ne {st : State} {loc loc' : Nat} {xs : Array Int}
    (hne : loc ≠ loc') :
    (st.setArr loc xs).heap[loc']? = st.heap[loc']? := by
  simp [setArr, Array.set!_eq_setIfInBounds, hne]

end State

/-- Embedding of LemmaScript's `Nullish Int` into `TSCore.Val`. -/
def _root_.Nullish.toTSVal : Nullish Int → Val
  | .undefined => .undefined
  | .null => .null
  | .value n => .int n

@[simp] theorem _root_.Nullish.toTSVal_null : Nullish.toTSVal .null = .null := rfl
@[simp] theorem _root_.Nullish.toTSVal_undefined : Nullish.toTSVal .undefined = .undefined := rfl
@[simp] theorem _root_.Nullish.toTSVal_value (n : Int) : Nullish.toTSVal (.value n) = .int n := rfl

inductive BinOp where
  | add | sub | mul | floorDiv | mod
  | eq | neq | lt | le | gt | ge
  | and | or | nullishCoalesce
  deriving Repr, DecidableEq

inductive UnOp where
  | neg | not
  deriving Repr, DecidableEq

inductive Expr where
  | var (name : String)
  | intLit (n : Int)
  | boolLit (b : Bool)
  | nullLit
  | undefLit
  | binop (op : BinOp) (lhs rhs : Expr)
  | unop (op : UnOp) (e : Expr)
  | arrLen (arr : Expr)
  | arrIdx (arr idx : Expr)
  deriving Repr, DecidableEq

inductive Stmt where
  | skip
  | letDecl (name : String) (init : Expr)
  | assign (name : String) (rhs : Expr)
  | arrSet (arrName : String) (idx val : Expr)
  | seq (s1 s2 : Stmt)
  | ite (cond : Expr) (thn els : Stmt)
  | whileLoop (cond : Expr) (body : Stmt)
  | forLoop (init : Stmt) (cond : Expr) (update : Stmt) (body : Stmt)
  | forOf (elemVar : String) (arrExpr : Expr) (body : Stmt)
  | breakStmt
  | continueStmt
  | ret (e : Expr)
  deriving Repr, DecidableEq

inductive ExecRes where
  | cont (st : State)
  | contLoop (st : State)
  | brk (st : State)
  | ret (v : Val) (st : State)
  | fail
  deriving Repr, DecidableEq

def evalExpr (st : State) : Expr → Option Val
  | .var x => st.env.get? x
  | .intLit n => some (.int n)
  | .boolLit b => some (.bool b)
  | .nullLit => some .null
  | .undefLit => some .undefined
  | .unop op e =>
    match op, evalExpr st e with
    | .neg, some (.int n) => some (.int (-n))
    | .not, some (.bool b) => some (.bool (!b))
    | _, _ => none
  | .binop .and lhs rhs =>
    match evalExpr st lhs with
    | some (.bool false) => some (.bool false)
    | some (.bool true) =>
      match evalExpr st rhs with
      | some (.bool b) => some (.bool b)
      | _ => none
    | _ => none
  | .binop .or lhs rhs =>
    match evalExpr st lhs with
    | some (.bool true) => some (.bool true)
    | some (.bool false) =>
      match evalExpr st rhs with
      | some (.bool b) => some (.bool b)
      | _ => none
    | _ => none
  | .binop .nullishCoalesce lhs rhs =>
    match evalExpr st lhs with
    | some .null => evalExpr st rhs
    | some .undefined => evalExpr st rhs
    | some v => some v
    | none => none
  | .binop .eq lhs rhs =>
    match evalExpr st lhs, evalExpr st rhs with
    | some v1, some v2 => some (.bool (decide (v1 = v2)))
    | _, _ => none
  | .binop .neq lhs rhs =>
    match evalExpr st lhs, evalExpr st rhs with
    | some v1, some v2 => some (.bool (decide (v1 ≠ v2)))
    | _, _ => none
  | .binop op lhs rhs =>
    match op, evalExpr st lhs, evalExpr st rhs with
    | .add, some (.int a), some (.int b) => some (.int (a + b))
    | .sub, some (.int a), some (.int b) => some (.int (a - b))
    | .mul, some (.int a), some (.int b) => some (.int (a * b))
    | .floorDiv, some (.int a), some (.int b) =>
      if b == 0 then none else some (.int (Int.fdiv a b))
    | .mod, some (.int a), some (.int b) =>
      if b == 0 then none else some (.int (Int.tmod a b))
    | .lt, some (.int a), some (.int b) => some (.bool (decide (a < b)))
    | .le, some (.int a), some (.int b) => some (.bool (decide (a ≤ b)))
    | .gt, some (.int a), some (.int b) => some (.bool (decide (a > b)))
    | .ge, some (.int a), some (.int b) => some (.bool (decide (a ≥ b)))
    | _, _, _ => none
  | .arrLen e =>
    match evalExpr st e with
    | some (.arrRef loc) =>
      match st.heap[loc]? with
      | some xs => some (.int xs.size)
      | none => none
    | _ => none
  | .arrIdx arrE idxE =>
    match evalExpr st arrE, evalExpr st idxE with
    | some (.arrRef loc), some (.int i) =>
      match st.heap[loc]? with
      | some xs =>
        if h : 0 ≤ i ∧ i.toNat < xs.size then
          some (.int xs[i.toNat])
        else
          none
      | none => none
    | _, _ => none

/-! ## Compositional expression evaluation lemmas (for tactic automation) -/

@[simp] theorem evalExpr_var (st : State) (x : String) :
    evalExpr st (.var x) = st.env.get? x := rfl

@[simp] theorem evalExpr_intLit (st : State) (n : Int) :
    evalExpr st (.intLit n) = some (.int n) := rfl

@[simp] theorem evalExpr_boolLit (st : State) (b : Bool) :
    evalExpr st (.boolLit b) = some (.bool b) := rfl

@[simp] theorem evalExpr_nullLit (st : State) :
    evalExpr st .nullLit = some .null := rfl

@[simp] theorem evalExpr_undefLit (st : State) :
    evalExpr st .undefLit = some .undefined := rfl

theorem evalExpr_not_bool {st : State} {e : Expr} {b : Bool}
    (h : evalExpr st e = some (.bool b)) :
    evalExpr st (.unop .not e) = some (.bool (!b)) := by
  simp [evalExpr, h]

theorem evalExpr_and_bool {st : State} {e1 e2 : Expr} {a b : Bool}
    (h1 : evalExpr st e1 = some (.bool a)) (h2 : evalExpr st e2 = some (.bool b)) :
    evalExpr st (.binop .and e1 e2) = some (.bool (a && b)) := by
  cases a <;> simp [evalExpr, h1, h2]

theorem evalExpr_or_bool {st : State} {e1 e2 : Expr} {a b : Bool}
    (h1 : evalExpr st e1 = some (.bool a)) (h2 : evalExpr st e2 = some (.bool b)) :
    evalExpr st (.binop .or e1 e2) = some (.bool (a || b)) := by
  cases a <;> simp [evalExpr, h1, h2]

theorem evalExpr_add {st : State} {e1 e2 : Expr} {a b : Int}
    (h1 : evalExpr st e1 = some (.int a)) (h2 : evalExpr st e2 = some (.int b)) :
    evalExpr st (.binop .add e1 e2) = some (.int (a + b)) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_sub {st : State} {e1 e2 : Expr} {a b : Int}
    (h1 : evalExpr st e1 = some (.int a)) (h2 : evalExpr st e2 = some (.int b)) :
    evalExpr st (.binop .sub e1 e2) = some (.int (a - b)) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_mul {st : State} {e1 e2 : Expr} {a b : Int}
    (h1 : evalExpr st e1 = some (.int a)) (h2 : evalExpr st e2 = some (.int b)) :
    evalExpr st (.binop .mul e1 e2) = some (.int (a * b)) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_floorDiv_pos {st : State} {e1 e2 : Expr} {a b : Int}
    (h1 : evalExpr st e1 = some (.int a)) (h2 : evalExpr st e2 = some (.int b))
    (hb : 0 < b) :
    evalExpr st (.binop .floorDiv e1 e2) = some (.int (a / b)) := by
  have hne : (b == 0) = false := beq_false_of_ne (by omega)
  have hfdiv : Int.fdiv a b = a / b := Int.fdiv_eq_ediv_of_nonneg a (Int.le_of_lt hb)
  simp [evalExpr, h1, h2, hne, hfdiv]

theorem evalExpr_mod_nz {st : State} {e1 e2 : Expr} {a b : Int}
    (h1 : evalExpr st e1 = some (.int a)) (h2 : evalExpr st e2 = some (.int b))
    (hb : b ≠ 0) :
    evalExpr st (.binop .mod e1 e2) = some (.int (Int.tmod a b)) := by
  have hne : (b == 0) = false := beq_false_of_ne hb
  simp [evalExpr, h1, h2, hne]

theorem evalExpr_eq_int {st : State} {e1 e2 : Expr} {a b : Int}
    (h1 : evalExpr st e1 = some (.int a)) (h2 : evalExpr st e2 = some (.int b)) :
    evalExpr st (.binop .eq e1 e2) = some (.bool (decide (a = b))) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_neq_int {st : State} {e1 e2 : Expr} {a b : Int}
    (h1 : evalExpr st e1 = some (.int a)) (h2 : evalExpr st e2 = some (.int b)) :
    evalExpr st (.binop .neq e1 e2) = some (.bool (decide (a ≠ b))) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_lt_int {st : State} {e1 e2 : Expr} {a b : Int}
    (h1 : evalExpr st e1 = some (.int a)) (h2 : evalExpr st e2 = some (.int b)) :
    evalExpr st (.binop .lt e1 e2) = some (.bool (decide (a < b))) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_le_int {st : State} {e1 e2 : Expr} {a b : Int}
    (h1 : evalExpr st e1 = some (.int a)) (h2 : evalExpr st e2 = some (.int b)) :
    evalExpr st (.binop .le e1 e2) = some (.bool (decide (a ≤ b))) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_gt_int {st : State} {e1 e2 : Expr} {a b : Int}
    (h1 : evalExpr st e1 = some (.int a)) (h2 : evalExpr st e2 = some (.int b)) :
    evalExpr st (.binop .gt e1 e2) = some (.bool (decide (a > b))) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_ge_int {st : State} {e1 e2 : Expr} {a b : Int}
    (h1 : evalExpr st e1 = some (.int a)) (h2 : evalExpr st e2 = some (.int b)) :
    evalExpr st (.binop .ge e1 e2) = some (.bool (decide (a ≥ b))) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_arrLen {st : State} {e : Expr} {loc : Nat} {xs : Array Int}
    (he : evalExpr st e = some (.arrRef loc))
    (hh : st.heap[loc]? = some xs) :
    evalExpr st (.arrLen e) = some (.int xs.size) := by
  simp [evalExpr, he, hh]

theorem evalExpr_arrIdx_int {st : State} {arrE idxE : Expr} {loc : Nat} {xs : Array Int} {i : Int}
    (ha : evalExpr st arrE = some (.arrRef loc))
    (hh : st.heap[loc]? = some xs)
    (hi : evalExpr st idxE = some (.int i))
    (hlo : 0 ≤ i) (hhi : i.toNat < xs.size) :
    evalExpr st (.arrIdx arrE idxE) = some (.int xs[i.toNat]!) := by
  have hpos : xs[i.toNat]! = xs[i.toNat] := getElem!_pos xs i.toNat hhi
  rw [hpos]
  simp [evalExpr, ha, hh, hi, hlo, hhi]

theorem evalExpr_arrIdx_nat {st : State} {arrE idxE : Expr} {loc : Nat} {xs : Array Int} {i : Nat}
    (ha : evalExpr st arrE = some (.arrRef loc))
    (hh : st.heap[loc]? = some xs)
    (hi : evalExpr st idxE = some (.int ↑i))
    (hlt : i < xs.size) :
    evalExpr st (.arrIdx arrE idxE) = some (.int xs[i]!) := by
  have h := evalExpr_arrIdx_int ha hh hi (Int.natCast_nonneg i) (by simpa using hlt)
  simpa using h

theorem evalExpr_intLit_nat (st : State) (n : Nat) :
    evalExpr st (.intLit ↑n) = some (.int ↑n) := rfl

theorem evalExpr_add_nat {st : State} {e1 e2 : Expr} {a b : Nat}
    (h1 : evalExpr st e1 = some (.int ↑a)) (h2 : evalExpr st e2 = some (.int ↑b)) :
    evalExpr st (.binop .add e1 e2) = some (.int ↑(a + b)) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_lt_nat {st : State} {e1 e2 : Expr} {a b : Nat}
    (h1 : evalExpr st e1 = some (.int ↑a)) (h2 : evalExpr st e2 = some (.int ↑b)) :
    evalExpr st (.binop .lt e1 e2) = some (.bool (decide (a < b))) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_le_nat {st : State} {e1 e2 : Expr} {a b : Nat}
    (h1 : evalExpr st e1 = some (.int ↑a)) (h2 : evalExpr st e2 = some (.int ↑b)) :
    evalExpr st (.binop .le e1 e2) = some (.bool (decide (a ≤ b))) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_gt_nat {st : State} {e1 e2 : Expr} {a b : Nat}
    (h1 : evalExpr st e1 = some (.int ↑a)) (h2 : evalExpr st e2 = some (.int ↑b)) :
    evalExpr st (.binop .gt e1 e2) = some (.bool (decide (a > b))) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_ge_nat {st : State} {e1 e2 : Expr} {a b : Nat}
    (h1 : evalExpr st e1 = some (.int ↑a)) (h2 : evalExpr st e2 = some (.int ↑b)) :
    evalExpr st (.binop .ge e1 e2) = some (.bool (decide (a ≥ b))) := by
  simp [evalExpr, h1, h2]

theorem evalExpr_eq_nat {st : State} {e1 e2 : Expr} {a b : Nat}
    (h1 : evalExpr st e1 = some (.int ↑a)) (h2 : evalExpr st e2 = some (.int ↑b)) :
    evalExpr st (.binop .eq e1 e2) = some (.bool (decide (a = b))) := by
  simp [evalExpr, h1, h2, Int.ofNat_inj]

theorem evalExpr_eq_bool {st : State} {e1 e2 : Expr} {a b : Bool}
    (h1 : evalExpr st e1 = some (.bool a)) (h2 : evalExpr st e2 = some (.bool b)) :
    evalExpr st (.binop .eq e1 e2) = some (.bool (decide (a = b))) := by
  simp [evalExpr, h1, h2]

/-! ## Nullish evaluation lemmas -/

theorem evalExpr_eq_null {st : State} {e : Expr} {x : Nullish Int}
    (h : evalExpr st e = some x.toTSVal) :
    evalExpr st (.binop .eq e .nullLit) = some (.bool x.isNull) := by
  cases x <;> simp [evalExpr, h, Nullish.isNull]

theorem evalExpr_neq_null {st : State} {e : Expr} {x : Nullish Int}
    (h : evalExpr st e = some x.toTSVal) :
    evalExpr st (.binop .neq e .nullLit) = some (.bool (!x.isNull)) := by
  cases x <;> simp [evalExpr, h, Nullish.isNull]

theorem evalExpr_eq_undef {st : State} {e : Expr} {x : Nullish Int}
    (h : evalExpr st e = some x.toTSVal) :
    evalExpr st (.binop .eq e .undefLit) = some (.bool x.isUndefined) := by
  cases x <;> simp [evalExpr, h, Nullish.isUndefined]

theorem evalExpr_neq_undef {st : State} {e : Expr} {x : Nullish Int}
    (h : evalExpr st e = some x.toTSVal) :
    evalExpr st (.binop .neq e .undefLit) = some (.bool (!x.isUndefined)) := by
  cases x <;> simp [evalExpr, h, Nullish.isUndefined]

theorem evalExpr_nullish_get {st : State} {e : Expr} {x : Nullish Int}
    (h : evalExpr st e = some x.toTSVal) (hv : x.isValue = true) :
    evalExpr st e = some (.int (x.get hv)) := by
  cases x with
  | undefined => simp [Nullish.isValue] at hv
  | null => simp [Nullish.isValue] at hv
  | value n => simpa [Nullish.get] using h

theorem evalExpr_nullishCoalesce_int {st : State} {e1 e2 : Expr} {x : Nullish Int} {fb : Int}
    (h1 : evalExpr st e1 = some x.toTSVal)
    (h2 : evalExpr st e2 = some (.int fb)) :
    evalExpr st (.binop .nullishCoalesce e1 e2) =
      some (.int (match x with | .value v => v | .null => fb | .undefined => fb)) := by
  cases x <;> simp [evalExpr, h1, h2]

/-! ## Fuel-indexed executable big-step evaluator for `TSCore` statements -/

mutual

def evalStmt : Nat → Stmt → State → Option ExecRes
  | 0, _, _ => none
  | _ + 1, .skip, st => some (.cont st)
  | _ + 1, .breakStmt, st => some (.brk st)
  | _ + 1, .continueStmt, st => some (.contLoop st)
  | _ + 1, .letDecl x e, st =>
    match evalExpr st e with
    | some v => some (.cont (st.setEnv x v))
    | none => some .fail
  | _ + 1, .assign x e, st =>
    if st.env.has x then
      match evalExpr st e with
      | some v => some (.cont (st.setEnv x v))
      | none => some .fail
    else
      some .fail
  | _ + 1, .arrSet arrName idxE valE, st =>
    match st.env.get? arrName with
    | some (.arrRef loc) =>
      match st.heap[loc]?, evalExpr st idxE, evalExpr st valE with
      | some xs, some (.int i), some (.int v) =>
        if 0 ≤ i ∧ i.toNat < xs.size then
          some (.cont (st.setArr loc (xs.set! i.toNat v)))
        else
          some .fail
      | _, _, _ => some .fail
    | _ => some .fail
  | _ + 1, .ret e, st =>
    match evalExpr st e with
    | some v => some (.ret v st)
    | none => some .fail
  | fuel + 1, .seq s1 s2, st =>
    match evalStmt fuel s1 st with
    | none => none
    | some (.cont st') => evalStmt fuel s2 st'
    | some (.contLoop st') => some (.contLoop st')
    | some (.brk st') => some (.brk st')
    | some (.ret v st') => some (.ret v st')
    | some .fail => some .fail
  | fuel + 1, .ite c thn els, st =>
    match evalExpr st c with
    | some (.bool true) => evalStmt fuel thn st
    | some (.bool false) => evalStmt fuel els st
    | _ => some .fail
  | fuel + 1, .whileLoop c body, st =>
    match evalExpr st c with
    | some (.bool false) => some (.cont st)
    | some (.bool true) =>
      match evalStmt fuel body st with
      | none => none
      | some (.cont st') => evalStmt fuel (.whileLoop c body) st'
      | some (.contLoop st') => evalStmt fuel (.whileLoop c body) st'
      | some (.brk st') => some (.cont st')
      | some (.ret v st') => some (.ret v st')
      | some .fail => some .fail
    | _ => some .fail
  | fuel + 1, .forLoop init c upd body, st =>
    match evalStmt fuel init st with
    | none => none
    | some (.cont st1) => evalForTail fuel c upd body st1
    | some (.contLoop _) => some .fail
    | some (.brk st1) => some (.brk st1)
    | some (.ret v st1) => some (.ret v st1)
    | some .fail => some .fail
  | fuel + 1, .forOf elemVar arrE body, st =>
    match evalExpr st arrE with
    | some (.arrRef loc) =>
      match st.heap[loc]? with
      | some _ => evalForOf fuel elemVar loc 0 body st
      | none => some .fail
    | _ => some .fail

def evalForTail : Nat → Expr → Stmt → Stmt → State → Option ExecRes
  | 0, _, _, _, _ => none
  | fuel + 1, c, upd, body, st =>
    match evalExpr st c with
    | some (.bool false) => some (.cont st)
    | some (.bool true) =>
      match evalStmt fuel body st with
      | none => none
      | some (.cont st') =>
        match evalStmt fuel upd st' with
        | none => none
        | some (.cont st'') => evalForTail fuel c upd body st''
        | some (.contLoop _) => some .fail
        | some (.brk _) => some .fail
        | some (.ret v st'') => some (.ret v st'')
        | some .fail => some .fail
      | some (.contLoop st') =>
        match evalStmt fuel upd st' with
        | none => none
        | some (.cont st'') => evalForTail fuel c upd body st''
        | some (.contLoop _) => some .fail
        | some (.brk _) => some .fail
        | some (.ret v st'') => some (.ret v st'')
        | some .fail => some .fail
      | some (.brk st') => some (.cont st')
      | some (.ret v st') => some (.ret v st')
      | some .fail => some .fail
    | _ => some .fail

def evalForOf : Nat → String → Nat → Nat → Stmt → State → Option ExecRes
  | 0, _, _, _, _, _ => none
  | fuel + 1, elemVar, loc, idx, body, st =>
    match st.heap[loc]? with
    | none => some .fail
    | some xs =>
      if h : idx < xs.size then
        let st1 := st.setEnv elemVar (.int xs[idx])
        match evalStmt fuel body st1 with
        | none => none
        | some (.cont st') => evalForOf fuel elemVar loc (idx + 1) body st'
        | some (.contLoop st') => evalForOf fuel elemVar loc (idx + 1) body st'
        | some (.brk st') => some (.cont st')
        | some (.ret v st') => some (.ret v st')
        | some .fail => some .fail
      else
        some (.cont st)

end

def StmtEval (s : Stmt) (st : State) (r : ExecRes) : Prop :=
  ∃ fuel, evalStmt fuel s st = some r

def StmtCont (s : Stmt) (st st' : State) : Prop :=
  StmtEval s st (.cont st')

def StmtContLoop (s : Stmt) (st st' : State) : Prop :=
  StmtEval s st (.contLoop st')

def StmtBrk (s : Stmt) (st st' : State) : Prop :=
  StmtEval s st (.brk st')

def StmtFail (s : Stmt) (st : State) : Prop :=
  StmtEval s st .fail

/-- Function return relation exposing both the returned `Val` and final `Heap`
(needed to observe mutated arrays returned by reference). -/
def FuncRet (body : Stmt) (st : State) (res : Val × Heap) : Prop :=
  ∃ env', StmtEval body st (.ret res.1 ⟨env', res.2⟩)

def FuncFail (body : Stmt) (st : State) : Prop :=
  StmtEval body st .fail ∨
  (∃ st', StmtEval body st (.cont st')) ∨
  (∃ st', StmtEval body st (.contLoop st')) ∨
  (∃ st', StmtEval body st (.brk st'))

/-- Continuing statement simulation (`cont` / `fail`). -/
abbrev tsStmtSim {σ₁ σ₂ : Type _}
    (R_in : State → σ₁ → Prop) (R_out : State → σ₂ → Prop)
    (s : Stmt) (target : σ₁ → Option σ₂) : Prop :=
  Sim R_in R_out (StmtCont s) (StmtFail s) target

/-- Loop-body statement simulation (`cont` → `yield`, `brk` → `done`, `fail` → `none`). -/
abbrev tsLoopBodySim {σ₁ σ₂ : Type}
    (R_in : State → σ₁ → Prop)
    (R_yield : State → σ₂ → Prop)
    (R_done : State → σ₂ → Prop)
    (s : Stmt) (target : σ₁ → Option (ForInStep σ₂)) : Prop :=
  Sim R_in (LoopStepRel R_yield R_done) (LoopStepSucc (StmtCont s) (StmtBrk s)) (StmtFail s) target

/-- Loop-body simulation for a C-style `for` loop with `continue` and `update`
(`cont` or `contLoop` followed by `update` → `yield`; `brk` → `done`; `fail` → `none`). -/
def ForBodyYield (body upd : Stmt) (st st'' : State) : Prop :=
  ∃ st', (StmtCont body st st' ∨ StmtContLoop body st st') ∧ StmtCont upd st' st''

def ForBodyFail (body upd : Stmt) (st : State) : Prop :=
  StmtFail body st ∨
  (∃ st', (StmtCont body st st' ∨ StmtContLoop body st st') ∧
    (StmtFail upd st' ∨ (∃ st'', StmtContLoop upd st' st'') ∨ (∃ st'', StmtBrk upd st' st'')))

abbrev tsForBodySim {σ₁ σ₂ : Type}
    (R_in : State → σ₁ → Prop)
    (R_yield : State → σ₂ → Prop)
    (R_done : State → σ₂ → Prop)
    (body upd : Stmt) (target : σ₁ → Option (ForInStep σ₂)) : Prop :=
  Sim R_in (LoopStepRel R_yield R_done)
    (LoopStepSucc (ForBodyYield body upd) (StmtBrk body))
    (ForBodyFail body upd)
    target

/-- Function body simulation (`ret` with final heap / `FuncFail`). -/
abbrev tsFuncSim {σ₁ σ₂ : Type _}
    (R_in : State → σ₁ → Prop) (R_out : Val × Heap → σ₂ → Prop)
    (body : Stmt) (target : σ₁ → Option σ₂) : Prop :=
  Sim R_in R_out (FuncRet body) (FuncFail body) target

end LemmaScriptValidate.TS

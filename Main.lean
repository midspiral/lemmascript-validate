import Generated

open LemmaScriptValidate.TS

private def parseIntList (s : String) : Except String (Array Int) := do
  let s := s.trimAscii.toString
  if s.isEmpty then return #[]
  let parts := s.splitOn ","
  let mut acc : Array Int := #[]
  for p in parts do
    let t := p.trimAscii.toString
    match t.toInt? with
    | some n => acc := acc.push n
    | none => throw s!"invalid integer: {t}"
  return acc

private def formatOutcome : Option ExecRes → String
  | none => "OUT_OF_FUEL"
  | some (.ret (.int n) _) => s!"OK:{n}"
  | some (.ret (.bool b) _) => s!"OK:{b}"
  | some (.ret (.arr xs) _) => s!"OK:{repr xs}"
  | some .fail => "FAIL"
  | some (.cont _) => "NO_RETURN"
  | some (.brk _) => "UNCAUGHT_BREAK"

/-- CLI evaluator executing the *exact* auto-generated `*AST` terms from
`Generated/*Valid.lean` for differential testing against Node.js. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["clamp", xs, los, his] =>
    match xs.toInt?, los.toInt?, his.toInt? with
    | some x, some lo, some hi =>
      let env : Env := [("x", .int x), ("lo", .int lo), ("hi", .int hi)]
      IO.println (formatOutcome (evalStmt 1000 Generated.Clamp.clampAST env))
      return 0
    | _, _, _ => IO.eprintln "invalid args"; return 1
  | ["linearSearch", arrStr, targetStr] =>
    match parseIntList arrStr, targetStr.toInt? with
    | .ok arr, some target =>
      let env : Env := [("arr", .arr arr), ("target", .int target)]
      IO.println (formatOutcome (evalStmt 10000 Generated.LinearSearch.linearSearchAST env))
      return 0
    | _, _ => IO.eprintln "invalid args"; return 1
  | ["maxElement", arrStr] =>
    match parseIntList arrStr with
    | .ok arr =>
      let env : Env := [("arr", .arr arr)]
      IO.println (formatOutcome (evalStmt 10000 Generated.MaxElement.maxElementAST env))
      return 0
    | .error err => IO.eprintln err; return 1
  | ["isSorted", arrStr] =>
    match parseIntList arrStr with
    | .ok arr =>
      let env : Env := [("arr", .arr arr)]
      IO.println (formatOutcome (evalStmt 10000 Generated.IsSorted.isSortedAST env))
      return 0
    | .error err => IO.eprintln err; return 1
  | ["binarySearch", arrStr, targetStr] =>
    match parseIntList arrStr, targetStr.toInt? with
    | .ok arr, some target =>
      let env : Env := [("arr", .arr arr), ("target", .int target)]
      IO.println (formatOutcome (evalStmt 10000 Generated.BinarySearch.binarySearchAST env))
      return 0
    | _, _ => IO.eprintln "invalid args"; return 1
  | _ =>
    IO.eprintln "usage: tsc-eval <clamp|linearSearch|maxElement|isSorted|binarySearch> ..."
    return 1

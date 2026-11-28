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

private def parseNullishInt (s : String) : Except String Val := do
  match s.trimAscii.toString with
  | "null" => return .null
  | "undefined" => return .undefined
  | t =>
    match t.toInt? with
    | some n => return .int n
    | none => throw s!"invalid nullish int: {t}"

private def formatIntArray (xs : Array Int) : String :=
  "[" ++ String.intercalate "," (xs.toList.map toString) ++ "]"

private def formatOutcome : Option ExecRes → String
  | none => "OUT_OF_FUEL"
  | some (.ret (.int n) _) => s!"OK:{n}"
  | some (.ret (.bool b) _) => s!"OK:{b}"
  | some (.ret .null _) => "OK:null"
  | some (.ret .undefined _) => "OK:undefined"
  | some (.ret (.arrRef loc) st) =>
    match st.heap[loc]? with
    | some xs => s!"OK:{formatIntArray xs}"
    | none => "DANGLING_REF"
  | some .fail => "FAIL"
  | some (.cont _) => "NO_RETURN"
  | some (.contLoop _) => "UNCAUGHT_CONTINUE"
  | some (.brk _) => "UNCAUGHT_BREAK"

/-- CLI evaluator executing the *exact* `*AST` terms from `Generated/*Valid.lean`
for differential testing against Node.js across all 15 validated modules. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["clamp", xs, los, his] =>
    match xs.toInt?, los.toInt?, his.toInt? with
    | some x, some lo, some hi =>
      let st : State := { env := [("x", .int x), ("lo", .int lo), ("hi", .int hi)] }
      IO.println (formatOutcome (evalStmt 1000 Generated.Clamp.clampAST st))
      return 0
    | _, _, _ => IO.eprintln "invalid args"; return 1
  | ["arraySum", arrStr] =>
    match parseIntList arrStr with
    | .ok arr =>
      let st : State := { env := [("arr", .arrRef 0)], heap := #[arr] }
      IO.println (formatOutcome (evalStmt 10000 Generated.ArraySum.arraySumAST st))
      return 0
    | .error err => IO.eprintln err; return 1
  | ["linearSearch", arrStr, targetStr] =>
    match parseIntList arrStr, targetStr.toInt? with
    | .ok arr, some target =>
      let st : State := { env := [("arr", .arrRef 0), ("target", .int target)], heap := #[arr] }
      IO.println (formatOutcome (evalStmt 10000 Generated.LinearSearch.linearSearchAST st))
      return 0
    | _, _ => IO.eprintln "invalid args"; return 1
  | ["maxElement", arrStr] =>
    match parseIntList arrStr with
    | .ok arr =>
      let st : State := { env := [("arr", .arrRef 0)], heap := #[arr] }
      IO.println (formatOutcome (evalStmt 10000 Generated.MaxElement.maxElementAST st))
      return 0
    | .error err => IO.eprintln err; return 1
  | ["isSorted", arrStr] =>
    match parseIntList arrStr with
    | .ok arr =>
      let st : State := { env := [("arr", .arrRef 0)], heap := #[arr] }
      IO.println (formatOutcome (evalStmt 10000 Generated.IsSorted.isSortedAST st))
      return 0
    | .error err => IO.eprintln err; return 1
  | ["binarySearch", arrStr, targetStr] =>
    match parseIntList arrStr, targetStr.toInt? with
    | .ok arr, some target =>
      let st : State := { env := [("arr", .arrRef 0), ("target", .int target)], heap := #[arr] }
      IO.println (formatOutcome (evalStmt 10000 Generated.BinarySearch.binarySearchAST st))
      return 0
    | _, _ => IO.eprintln "invalid args"; return 1
  | ["arrayContains", arrStr, targetStr] =>
    match parseIntList arrStr, targetStr.toInt? with
    | .ok arr, some target =>
      let st : State := { env := [("arr", .arrRef 0), ("target", .int target)], heap := #[arr] }
      IO.println (formatOutcome (evalStmt 10000 Generated.ArrayContains.arrayContainsAST st))
      return 0
    | _, _ => IO.eprintln "invalid args"; return 1
  | ["countOdds", arrStr] =>
    match parseIntList arrStr with
    | .ok arr =>
      let st : State := { env := [("xs", .arrRef 0)], heap := #[arr] }
      IO.println (formatOutcome (evalStmt 10000 Generated.CountOdds.countOddsAST st))
      return 0
    | .error err => IO.eprintln err; return 1
  | ["countKeep", arrStr] =>
    match parseIntList arrStr with
    | .ok arr =>
      let st : State := { env := [("items", .arrRef 0)], heap := #[arr] }
      IO.println (formatOutcome (evalStmt 10000 Generated.CountKeep.countKeepAST st))
      return 0
    | .error err => IO.eprintln err; return 1
  | ["switchEmptyArm", tagStr] =>
    match tagStr.toInt? with
    | some code =>
      let st : State := { env := [("t", .int code)] }
      IO.println (formatOutcome (evalStmt 1000 Generated.SwitchEmptyArm.switchEmptyArmAST st))
      return 0
    | none => IO.eprintln "invalid args"; return 1
  | ["floorDiv", aStr, bStr] =>
    match aStr.toInt?, bStr.toInt? with
    | some a, some b =>
      let st : State := { env := [("a", .int a), ("b", .int b)] }
      IO.println (formatOutcome (evalStmt 1000 Generated.FloorDiv.floorDivAST st))
      return 0
    | _, _ => IO.eprintln "invalid args"; return 1
  | ["switchGuardedBreak", tagStr, flagStr] =>
    match tagStr.toInt?, (if flagStr == "true" then some true else if flagStr == "false" then some false else none) with
    | some code, some fl =>
      let st : State := { env := [("t", .int code), ("flag", .bool fl)] }
      IO.println (formatOutcome (evalStmt 1000 Generated.SwitchGuardedBreak.switchGuardedBreakAST st))
      return 0
    | _, _ => IO.eprintln "invalid args"; return 1
  | ["classifyNullish", valStr] =>
    match parseNullishInt valStr with
    | .ok v =>
      let st : State := { env := [("value", v)] }
      IO.println (formatOutcome (evalStmt 1000 Generated.Nullish.classifyNullishAST st))
      return 0
    | .error err => IO.eprintln err; return 1
  | ["defaultNullish", valStr, fbStr] =>
    match parseNullishInt valStr, fbStr.toInt? with
    | .ok v, some fb =>
      let st : State := { env := [("value", v), ("fallback", .int fb)] }
      IO.println (formatOutcome (evalStmt 1000 Generated.Nullish.defaultNullishAST st))
      return 0
    | _, _ => IO.eprintln "invalid args"; return 1
  | ["incrementNullish", valStr] =>
    match parseNullishInt valStr with
    | .ok v =>
      let st : State := { env := [("value", v)] }
      IO.println (formatOutcome (evalStmt 1000 Generated.Nullish.incrementNullishAST st))
      return 0
    | .error err => IO.eprintln err; return 1
  | ["reassignInIf", valStr] =>
    match parseNullishInt valStr with
    | .ok v =>
      let st : State := { env := [("input", v)] }
      IO.println (formatOutcome (evalStmt 1000 Generated.OptionReassign.reassignInIfAST st))
      return 0
    | .error err => IO.eprintln err; return 1
  | ["reassignAfterEarlyReturn", valStr] =>
    match parseNullishInt valStr with
    | .ok v =>
      let st : State := { env := [("input", v)] }
      IO.println (formatOutcome (evalStmt 1000 Generated.OptionReassign.reassignAfterEarlyReturnAST st))
      return 0
    | .error err => IO.eprintln err; return 1
  | ["swap", arrStr, iStr, jStr] =>
    match parseIntList arrStr, iStr.toInt?, jStr.toInt? with
    | .ok arr, some i, some j =>
      let st : State := { env := [("arr", .arrRef 0), ("i", .int i), ("j", .int j)], heap := #[arr] }
      IO.println (formatOutcome (evalStmt 1000 Generated.Swap.swapAST st))
      return 0
    | _, _, _ => IO.eprintln "invalid args"; return 1
  | ["liveAliasSwap", arrStr, iStr, jStr] =>
    match parseIntList arrStr, iStr.toInt?, jStr.toInt? with
    | .ok arr, some i, some j =>
      let st : State := { env := [("arr", .arrRef 0), ("i", .int i), ("j", .int j)], heap := #[arr] }
      IO.println (formatOutcome (evalStmt 1000 Generated.Swap.liveAliasSwapAST st))
      return 0
    | _, _, _ => IO.eprintln "invalid args"; return 1
  | _ =>
    IO.eprintln "usage: tsc-eval <example> [args...]"
    return 1

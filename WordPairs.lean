module
public meta import Lean
public meta section
namespace WordPairs
open Lean Elab Command

def emit (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .error msg => throwError "generated command: {msg}"
  | .ok stx => elabCommand stx

def lit (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

def permutation (rank : Nat) : CommandElabM String := do
  let mut z := rank
  let mut pool := List.range 13
  let mut value := ""
  let digits := "0123456789abc".toList
  for _ in [:13] do
    let j := z % pool.length
    z := z / pool.length
    let some x := pool[j]? | throwError "bad image"
    let some c := digits[x]? | throwError "bad hex"
    if x != 0 || pool.length > 1 then
      value := String.singleton c ++ value
    pool := pool.eraseIdx j
  unless z == 0 do throwError "invalid permutation"
  return "0x" ++ value

/-- `ms` is de lijst zoals die in de stelling staat -/
def branchBody (ms : List Nat) (v i mode : Nat) : CommandElabM String := do
  let x := v % 16
  let y := v / 16 % 16
  unless x < y && y < 13 do throwError "bad pivot"
  let mut z := v / 256
  let mut cases := #[]
  let mut masks := #[]
  let mut terms := #[]
  for _ in [:12] do
    if z == 0 then break
    let m := z % 16
    unless m ≤ 13 && m != x && m != y do throwError "bad mask"
    let ren := z / 16 % 2
    let mut back := z / 32 % 8
    z := z / 256
    if back == 0 then
      back := z % 65536
      z := z / 65536
      unless back ≥ 8 do throwError "bad long delta"
    unless back ≤ i do throwError "missing child"
    let mut child := "n" ++ toString (i-back)
    if ren == 1 then
      let w ← permutation (z % 8589934592)
      z := z / 8589934592
      child := "EFLSnel.hernoem " ++ w ++ " (by decide +kernel) " ++ child
    masks := masks.push (2^x + 2^y + (if m == 13 then 0 else 2^m) : Nat)
    terms := terms.push child
    cases := cases.push ("\n  · exact " ++ child)
  unless z == 0 && masks.size ≥ 2 do throwError "invalid branches"
  -- Snelle weg: geen bekende lijn bevat al beide spilpunten. Anders de oude controle.
  if ms.all fun m => !(m.testBit x && m.testBit y) then
    let ex := ms.foldr (fun m s => "(EFLWordCover.cons EFLMaskTable.c" ++ toString m ++ " " ++ s ++ ")") "EFLWordCover.empty"
    let body := terms.foldr (fun t s => "(EFLSnel.volgende (" ++ t ++ ") " ++ s ++ ")") "EFLSnel.klaar"
    return "  exact EFLSnel.vertak (ls := " ++ lit masks.toList ++ ") " ++ ex ++ " EFLSnel.v" ++ toString x ++
      " EFLSnel.v" ++ toString y ++ " (by decide +kernel) " ++ body
  let check := if mode == 0 then "(by decide +kernel)" else
    "(branches_of_slot EFLPairSlotTable.c" ++ toString x ++ "_" ++ toString y ++ " (by decide +kernel))"
  let names := String.intercalate " | " (List.replicate masks.size "rfl")
  return "  apply Done.branch " ++ toString x ++ " " ++ toString y ++ " " ++ lit masks.toList ++
    " " ++ check ++ "\n  intro m hm\n  simp at hm\n  rcases hm with " ++ names ++ String.join cases.toList

elab "pwBlock " ws:ident mode:num first:num data:num* : command => do
  let family := ws.getId.toString
  unless family.startsWith "EFLWords" && family.toList.all (fun c => c.isAlphanum) do
    throwError "bad Words identifier"
  unless mode.getNat ≤ 1 && data.size > 0 && data.size ≤ 64 do throwError "bad block"
  let mut prev : List Nat := []
  let mut i := first.getNat
  for tok in data do
    let v := tok.getNat
    let d := v % 64
    unless d ≤ prev.length do throwError "bad reference"
    let mut z := v / 4096
    let mut part := #[]
    for _ in [:v / 64 % 64] do
      let a := z % 8192
      if a == 0 then throwError "bad digit"
      part := part.push a
      z := z / 8192
    let ms := part.toList ++ prev.drop d
    unless ms.length > 0 && ms.length < 64 do throwError "bad size"
    let n := toString i
    emit ("def ms" ++ n ++ " : List Nat := " ++ lit ms)
    let proof ← if z != 0 then branchBody ms z i mode.getNat else
      pure ("  exact leaf_rev (ms := " ++ family ++ ".ms" ++ n ++ ") (by decide +kernel) " ++ family ++ ".ok" ++ n)
    emit ("theorem n" ++ n ++ " : Done ms" ++ n ++ " := by\n" ++ proof)
    prev := ms
    i := i+1
end WordPairs

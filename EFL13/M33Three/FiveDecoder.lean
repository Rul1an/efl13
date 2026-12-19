module
public meta import Lean
public meta section
namespace FiveDecoder
open Lean Elab Command

def emit (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .error msg => throwError "Five: {msg}"
  | .ok stx => elabCommand stx

def clause (r i a b : Nat) : String :=
  "theorem c" ++ toString i ++ " : Clause (A " ++ (if r == 1 then "R" else "P") ++
  ") " ++ toString a ++ " " ++ toString b ++ " :=\n  "

/-- Prefix traversal, read backwards from the least significant bits.
An even byte gives a pivot, an odd 18-bit code a reference to a preceding clause. -/
elab "fiveRes " r:num i:num a:num b:num data:num : command => do
  let mut z := data.getNat
  let mut stack : List String := []
  for _ in [:z.log2 / 8 + 1] do
    if z == 1 then break
    if z % 2 == 1 then
      let k := z / 2 % 131072
      unless k < i.getNat do throwError "invalid clause reference"
      stack := ("(c" ++ toString k ++ " h)") :: stack
      z := z / 262144
    else
      let x :: y :: tail := stack | throwError "missing resolution arguments"
      stack := ("(Res.cut " ++ toString (z / 2 % 128) ++ " " ++ x ++ " " ++ y ++ ")") :: tail
      z := z / 256
  let [termText] := stack | throwError "bad resolution stack"
  unless r.getNat < 2 && z == 1 do throwError "bad resolution code"
  emit (clause r.getNat i.getNat a.getNat b.getNat ++ termText)
end FiveDecoder

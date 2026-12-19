module
public meta import Q9Decoder
public meta section
namespace Q9Decoder
open Lean Elab Command

def pairNat (x y : Nat) := "(" ++ toString x ++ "," ++ toString y ++ ")"

elab "q9rup " args:num* : command => do
  let mut db : Array (Nat × Nat) := #[]
  for arg in args do
    let i := db.size
    let mut z := arg.getNat / 256
    let mut v := 0
    for _ in [:arg.getNat % 256] do
      v := v ||| (1 <<< (z % 256))
      z := z / 256
    let mut a := v % 2^128
    let mut b := v / 2^128
    db := db.push (a,b)
    let stmt := "private theorem h" ++ toString i ++ " : holds v " ++ pairNat a b ++ " :="
    let k := z % 256
    z := z / 256
    if k < 255 then
      unless z == 0 do throwError "bad initial clause"
      emit (stmt ++ " block" ++ toString k ++ " h _ (by decide +kernel)")
    else
      if z == 0 then throwError "empty derivation"
      let mut proof := #[]
      for _ in [:z.log2 / 12 + 1] do
        if z == 0 then break
        let r := z % 4096
        unless r > 0 && r ≤ i do throwError "bad clause number"
        z := z / 4096
        let (x,y) := db[r-1]!
        let u := x - (x &&& a)
        let w := y - (y &&& b)
        let d := u ||| w
        let clauses := pairNat a b ++ " " ++ pairNat x y
        let prev := " rfl (h" ++ toString (r-1) ++ " h)"
        if z == 0 then
          unless d == 0 do throwError "open conflict"
          proof := proof.push ("\n  @done v " ++ clauses ++ prev)
        else
          unless d > 0 && (d &&& (d-1)) == 0 && (u == 0 || w == 0) do throwError "nonunit"
          let sign := if u == 0 then " false" else " true"
          proof := proof.push ("\n  @unit v " ++ clauses ++ " " ++ toString d.log2 ++ sign ++ prev ++ " <|")
          a := a ||| w
          b := b ||| u
      emit (stmt ++ String.join proof.toList)
end Q9Decoder

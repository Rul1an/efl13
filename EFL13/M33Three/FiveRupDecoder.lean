module
public meta import EFL13.M33Three.FiveDecoder
public meta section
namespace FiveDecoder
open Lean Elab Command

def rupPair (a b : Nat) := "(" ++ toString a ++ "," ++ toString b ++ ")"

/-- The first two 40-bit fields encode a clause. For an input leaf the
remaining field names a block. For a derived clause it gives 13-bit references
followed by a sentinel. Recover the forced literals one by one. -/
elab "fiveRup " leaves:num args:num* : command => do
  unless leaves.getNat < args.size && args.size ≤ 8192 do throwError "bad RUP size"
  for i in [:args.size] do
    let x := args[i]!.getNat
    let mut a := x % (2^40)
    let mut b := x / (2^40) % (2^40)
    let mut z := x / (2^80)
    let hdr := "private theorem h" ++ toString i ++ " : holds v " ++ rupPair a b ++ " :="
    if i < leaves.getNat then
      emit (hdr ++ " block" ++ toString z ++ " h _ (by decide +kernel)")
    else
      let mut lines := #[hdr]
      unless z ≥ 8192 do throwError "missing RUP witness"
      for _ in [:z.log2 / 13] do
        let j := z % 8192
        z := z / 8192
        unless j < i do throwError "forward RUP reference"
        let t := args[j]!.getNat
        let u := t % (2^40)
        let v := t / (2^40) % (2^40)
        let pair := " v " ++ rupPair a b ++ " " ++ rupPair u v
        let link := " rfl (h" ++ toString j ++ " h)"
        let l := u - (u &&& a)
        let r := v - (v &&& b)
        if z == 1 then
          unless l == 0 && r == 0 do throwError "RUP not closed"
          lines := lines.push ("  @done" ++ pair ++ link)
        else
          let k := (l+r).log2
          unless (l == 0 || r == 0) && l+r == 2^k do throwError "RUP not unit"
          let side := if l == 0 then " false" else " true"
          lines := lines.push ("  @unit" ++ pair ++ " " ++ toString k ++ side ++ link ++ " <|")
          a := a ||| r
          b := b ||| l
      unless z == 1 do throwError "bad RUP code"
      emit (String.intercalate "\n" lines.toList)
end FiveDecoder

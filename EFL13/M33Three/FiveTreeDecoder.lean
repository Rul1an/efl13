module
public meta import EFL13.M33Three.FiveDecoder
public meta section
namespace FiveDecoder
open Lean Elab Command

def hname (c n : Nat) := "h" ++ toString c ++ "_" ++ toString n
def flipH (s : String) (i : Nat) := if i % 2 == 0 then s else "(sym " ++ s ++ ")"

/-- Prefix tree. A split records a clause and its row mask. A leaf either
calls stop with the current hypotheses or checks a collision by two kernel decisions. -/
elab "fiveTree " node:num pre:num n:num args:num* : command => do
  let mut header := "theorem stop" ++ toString node.getNat ++ " {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) (rule : Reject P)"
  let mut init : Array String := #[]
  let start := pre.getNat + n.getNat
  unless start < args.size && n.getNat ≤ 128 do throwError "bad tree size"
  for i in [:pre.getNat] do
    let x := args[i]!.getNat
    let h := hname (x / 8388608) (x / 65536 % 128)
    init := init.push h
    header := header ++ "\n    (" ++ h ++ " : P (decode 8 " ++ toString (x / 256 % 256) ++
      ") (decode 8 " ++ toString (x % 256) ++ "))"
  let mut todo : List (Array String) := [init]
  let mut lines := #[header ++ " : False := by"]
  for i in [start:args.size] do
    let mut z := args[i]!.getNat
    for _ in [:z.log2 / 8] do
      let hs :: tail := todo | throwError "excess tree entry"
      todo := tail
      let w := z % 256
      z := z / 256
      let pad := String.ofList (List.replicate (2 * (max 1 (hs.size - pre.getNat))) ' ')
      let tab := if hs.size == pre.getNat then pad else pad ++ "· "
      if w ≥ 128 then
        unless w - 128 < n.getNat do throwError "bad split index"
        let entry := args[pre.getNat + w - 128]!.getNat
        let c := entry % 512
        let mask := entry / 512
        unless 0 < mask && mask < 2^68 do throwError "bad branch mask"
        let names := ((List.range 68).filter fun j => mask.testBit j).map (hname c)
        lines := lines.push (tab ++ "rcases c" ++ toString c ++ " sym bad with " ++ String.intercalate " | " names)
        for h in names.reverse do
          todo := hs.push h :: todo
      else if w ≥ 48 then
        lines := lines.push (tab ++ "exact stop" ++ toString (w-48) ++ " sym bad rule " ++ String.intercalate " " hs.toList)
      else
        let some u := hs[w/4]? | throwError "bad collision index"
        let some v := hs.back? | throwError "no last hypothesis"
        lines := lines.push (tab ++ "exact collides rule " ++ flipH u (w/2) ++ " " ++ flipH v w ++ " (by decide +kernel) (by decide +kernel)")
    unless z == 1 do throwError "truncated tree code"
  unless todo.isEmpty do throwError "missing cases"
  emit (String.intercalate "\n" lines.toList)
end FiveDecoder

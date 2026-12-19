module
public meta import WordPairs
public meta section
namespace WordPairs
open Lean Elab Command

elab "pwForward " ws:ident mode:num first:num data:num* : command => do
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
    emit ("def ms" ++ n ++ " : List Nat := " ++ lit ms.reverse)
    let proof ← if z != 0 then branchBody ms.reverse z i mode.getNat else
      pure ("  exact Done.leaf (by decide +kernel) " ++ family ++ ".ok" ++ n)
    emit ("theorem n" ++ n ++ " : Done ms" ++ n ++ " := by\n" ++ proof)
    prev := ms
    i := i+1
end WordPairs

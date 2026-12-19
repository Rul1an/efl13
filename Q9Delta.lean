module
public meta import Q9Decoder
public meta section
namespace Q9Decoder
open Lean Elab Command

elab "q9delta " idx:num text:str : command => do
  let chars ← text.getString.toList.mapM digit
  let ds := chars.toArray
  let mut seen : Array Nat := #[0]
  let mut b := 0
  let mut p := 0
  for i in [:64] do
    unless p+1 < ds.size do throwError "truncated descriptor"
    let some old := seen[ds[p]!]? | throwError "forward clause"
    let n := ds[p+1]!
    p := p+2
    let mut clause := old
    let mut bits := 0
    let mut avail := 0
    for _ in [:n] do
      for _ in [:2] do
        if avail ≥ 8 then break
        unless p < ds.size do throwError "truncated bits"
        bits := bits ||| (ds[p]! <<< avail)
        avail := avail+6
        p := p+1
      clause := clause ^^^ (1 <<< (bits%256))
      bits := bits / 256
      avail := avail-8
    unless bits == 0 do throwError "bad padding"
    seen := seen.push clause
    b := b ||| (clause <<< (256*i))
  unless p == ds.size do throwError "trailing bits"
  emit ("def b" ++ toString idx.getNat ++ " : Nat := " ++ toString b)
end Q9Decoder

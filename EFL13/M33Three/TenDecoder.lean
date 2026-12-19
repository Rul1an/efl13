module
public meta import Lean
public meta section
namespace TenDecoder
open Lean Elab Command

def emit (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .error msg => throwError "Ten: {msg}"
  | .ok stx => elabCommand stx

def masks (v : Nat) : Array Nat := Id.run do
  let mut xs := #[]
  for i in [:v.log2 / 13 + 1] do
    xs := xs.push ((v >>> (13*i)) % 8192)
  return xs

/-- Print large rows in 15-digit groups, preserving zero fields. -/
def hex (v : Nat) : String := Id.run do
  let mut ds := []
  let mut x := v
  for _ in [:v.log2 / 60] do
    let mut q := x % (2^60)
    for _ in [:15] do
      ds := Nat.digitChar (q%16) :: ds
      q := q / 16
    x := x >>> 60
  return "0x" ++ String.ofList (Nat.toDigits 16 x ++ ds)

def columns (n : Nat) (ws : Array Nat) : Array (Array Nat) := Id.run do
  let mut cs := #[]
  for i in [:n] do
    let mut col : Array Nat := #[0,0,0,0,0]
    for j in [:ws.size] do
      let q := (ws[j]! >>> (4*i)) % 16
      if q < 13 then col := col.modify 0 (· + (1 <<< j))
      for k in [:4] do
        if q.testBit k then col := col.modify (k+1) (· + (1 <<< j))
    cs := cs.push col
  return cs

/-- Entry 0 represents an impossible pair. Other entries are one plus the
intersection of palette masks, with equal colours excluded for a shared point. -/
def grid (mode width : Nat) (xs : Array Nat) (cs : Array (Array Nat)) : CommandElabM Unit := do
  let lane := 2^((width-1).log2+1)
  let mut rows : Array String := #[]
  let mut strips : Array String := #[]
  for i in [:xs.size] do
    let a := cs[i]!
    let mut m := 0
    let mut u := 0
    let mut v := 0
    for j in [:xs.size] do
      let common := xs[i]! &&& xs[j]!
      if common &&& (common - 1) != 0 then continue
      let b := cs[j]!
      let mut p := a[0]! &&& b[0]!
      if common != 0 then
        let mut diff := 0
        for k in [1:5] do
          diff := diff ||| (a[k]! ^^^ b[k]!)
        p := p &&& diff
      if mode != 1 then m := m ||| ((p+1) <<< (width*j))
      if mode != 0 then
        u := u ||| (1 <<< (lane*j))
        v := v ||| (p <<< (lane*j))
    if mode != 1 then rows := rows.push (hex m)
    if mode != 0 then strips := strips.push ("⟨" ++ hex u ++ "," ++ hex v ++ "⟩")
  if mode != 1 then
    emit ("def matrix : Matrix := ⟨" ++ toString width ++ ",#[" ++ String.intercalate "," rows.toList ++ "]⟩")
  if mode != 0 then
    let sep := if mode == 1 then "\n" else ""
    emit ("def strips : Array Row := #[" ++ sep ++ String.intercalate ("," ++ sep) strips.toList ++ "]")

elab "tenGrid " mode:num code:num ws:num* : command => do
  unless mode.getNat < 2 && code.getNat > 0 && ws.size > 0 do throwError "bad grid"
  let xs := masks code.getNat
  let data := ws.map (·.getNat)
  grid mode.getNat (data.size+1) xs (columns xs.size data)
end TenDecoder

module
public meta import Lean
public meta section
namespace OuterDecoder
open Lean Elab Command

def digit (c : Char) : CommandElabM Nat := do
  let i := c.toNat
  if 48 ≤ i && i < 58 then return i-48
  if 65 ≤ i && i < 91 then return i-55
  if 97 ≤ i && i < 123 then return i-61
  if i == 43 then return 62
  if i == 47 then return 63
  throwError "bad digit"

def number (a : Array Nat) (i count : Nat) : CommandElabM Nat := do
  unless i+count ≤ a.size do throwError "truncated number"
  let mut z := 0
  for j in [:count] do z := z ||| (a[i+j]! <<< (6*j))
  return z

def permutation (v : Nat) : CommandElabM Nat := do
  let mut z := v
  let mut pool := List.range 13
  let mut w := 0
  for i in [:13] do
    let j := z % pool.length
    z := z / pool.length
    let some x := pool[j]? | throwError "bad image"
    w := w ||| (x <<< (4*i))
    pool := pool.eraseIdx j
  unless z == 0 do throwError "bad permutation"
  return w

def links (a : Array Nat) (start : Nat) : CommandElabM (Array Nat) := do
  let mut old := 0xcba9876543210
  let mut k := 0
  let mut i := start
  let mut out := #[]
  for _ in [:a.size] do
    if i == a.size then break
    let tag := a[i]! / 4
    let len := a[i]! % 4
    let d ← number a (i+1) len
    i := i+1+len
    if d % 2 == 0 then k := k + d/2
    else
      unless k > d/2 do throwError "negative target"
      k := k - (d/2+1)
    if tag == 7 then
      let code ← number a i 2
      i := i+2
      let x := 4 * (code % 13)
      let y := 4 * (code / 13)
      unless x < y && y < 52 do throwError "bad swap"
      let v := ((old >>> x) ^^^ (old >>> y)) % 16
      old := old ^^^ ((v <<< x) ||| (v <<< y))
    else if tag < 7 then
      let r ← number a i tag
      i := i+tag
      old ← permutation r
    else
      unless tag == 8 do throwError "bad tag"
    out := out.push ((k <<< 52) ||| old)
  return out

def payload (xs : Array Nat) (mode : Nat) (qual : String) : String := Id.run do
  if mode == 0 then return "[" ++ String.intercalate ", " (xs.toList.map toString) ++ "]"
  let mut chunks := #[]
  for start in [:xs.size:64] do
    let group := xs.extract start (start+64)
    let w := 4 * ((group.foldl max 0).log2 / 4 + 1)
    let mut z := 0
    for j in [:group.size] do z := z ||| (group[j]! <<< (w*j))
    chunks := chunks.push (qual ++ "packedWords " ++ toString w ++ " " ++ toString group.size ++ " " ++ toString z)
  return "(" ++ String.intercalate " ++ " chunks.toList ++ ")"

def leaf (s : String) (mode depth : Nat) (qual : String) : CommandElabM String := do
  let nums ← s.toList.mapM digit
  let a := nums.toArray
  unless a.size ≥ 3 do throwError "missing header"
  let mut ms : Array Nat := #[]
  let mut xs : Array Nat := #[]
  if a[2]! == 21 then
    for j in [:depth] do ms := ms.push (← number a (3+3*j) 3)
    xs ← links a (3+3*depth)
  else
    let refl := a[2]! == 15
    unless refl || a[2]! == 16 do throwError "bad payload"
    if refl then
      let r ← number a 3 6
      xs := #[0, ← permutation r]
    else xs := #[1]
    let start := if refl then 9 else 3
    unless a.size ≥ start + 3*depth && (a.size-start)%3 == 0 do throwError "bad colours"
    for j in [start:a.size:3] do
      let x ← number a j 3
      if ms.size < depth then ms := ms.push (x/16)
      xs := xs.push x
    ms := ms.toList.mergeSort.toArray
  let mut code := 0
  for i in [:ms.size] do
    unless ms[i]! < 8192 do throwError "bad mask"
    code := code ||| (ms[i]! <<< (13*i))
  let left := String.join (List.replicate a[0]! (qual ++ "Tab.node ("))
  let right := String.join (List.replicate a[1]! ")")
  return left ++ qual ++ "Tab.leaf " ++ toString code ++ " " ++ payload xs mode qual ++ right

elab "outerData " nm:ident mode:num depth:num args:str* : command => do
  let name := nm.getId.toString
  unless name.startsWith "D" && name.toList.all (fun c => c.isAlphanum || c == '_') do throwError "bad name"
  unless mode.getNat ≤ 2 && depth.getNat ≤ 16 do throwError "bad parameters"
  let qual := if mode.getNat == 2 then "EFLTable." else ""
  let mut lines := #[]
  for arg in args do lines := lines.push (← leaf arg.getString mode.getNat depth.getNat qual)
  let src := "def " ++ name ++ " : " ++ qual ++ "Tab :=\n" ++ String.intercalate "\n (" lines.toList
  match Parser.runParserCategory (← getEnv) `command src with
  | .error msg => throwError "generated command: {msg}"
  | .ok stx => elabCommand stx
end OuterDecoder

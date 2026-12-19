module
public meta import Lean
public meta section
namespace MixedColorDecoder
open Lean Elab Command

def emit (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .error msg => throwError "Color: {msg}"
  | .ok stx => elabCommand stx

def digits (s : String) : CommandElabM Nat := do
  let mut z := 0
  for c in s.toList do
    let x := c.toNat
    unless 35 ≤ x && x ≤ 126 && x != 92 do throwError "invalid color character"
    z := z * 91 + (if x < 92 then x-35 else x-36)
  return z

def tables (word : Nat) : Array Nat × Array Nat := Id.run do
  let w := word.log2 / 13 + 1
  let mut keep := #[]
  let mut conflicts := #[]
  for i in [:w] do
    let x := (word >>> (13*i)) % 8192
    let mut k := 0
    let mut c := 0
    for j in [:w] do
      let y := (word >>> (13*j)) % 8192
      let b := x &&& y
      let once := b &&& (b-1) == 0
      if x == y || once then k := k + (1 <<< j)
      if b != 0 && once then c := c + (1 <<< j)
    keep := keep.push k
    conflicts := conflicts.push c
  return (keep,conflicts)

def without (a p : Nat) := a - (a &&& (1 <<< p))

/-- Restore the precise EFLPacked stream, including the original order of
the members of each colour class. At a leaf the first ranks choose among
compatible colours and the second ranks undo the within-class permutation. -/
def restore (ks cs : Array Nat) (a fuel stream : Nat) : CommandElabM Nat := do
  let mut todo := [(a,fuel)]
  let mut z := stream
  let mut result := 0
  let mut offset := 0
  for _ in [:stream.log2+1] do
    let (active,depth) :: rest := todo | break
    todo := rest
    unless depth > 0 do throwError "insufficient depth"
    if z % 2 == 1 then
      let p := z / 2 % 256
      unless p < ks.size do throwError "invalid pivot"
      todo := (active &&& ks[p]!,depth-1) :: (without active p,depth-1) :: todo
      result := result + ((2*p+1) <<< offset)
      offset := offset+14
      z := z / 512
    else
      let n := z / 2 % 16
      unless n ≤ 13 do throwError "too many colours"
      z := z / 32
      result := result + ((2*n) <<< offset)
      offset := offset+5
      let mut masks : Array Nat := Array.replicate n 0
      let mut groups : Array (List Nat) := Array.replicate n []
      for j in [:cs.size] do
        if !active.testBit j then continue
        let mut allowed : Array Nat := #[]
        for c in [:n] do
          if cs[j]! &&& masks[c]! == 0 then allowed := allowed.push c
        unless allowed.size > 0 do throwError "no compatible colour"
        let k := allowed[z % allowed.size]!
        z := z / allowed.size
        masks := masks.modify k (· + (1 <<< j))
        groups := groups.modify k (j :: ·)
      for g in groups do
        let mut left := g
        unless g.length < 128 do throwError "oversize class"
        result := result + (g.length <<< offset)
        offset := offset + 7
        for _ in [:g.length] do
          let i := z % left.length
          z := z / left.length
          result := result + (left[i]! <<< offset)
          offset := offset + 13
          left := left.eraseIdx i
  unless todo.isEmpty && z == 1 do throwError "incomplete tree"
  return result

def hex (n : Nat) := "0x" ++ String.ofList (Nat.toDigits 16 n)

elab "mixedColor " cid:num first:num word:num streams:str* : command => do
  let id := toString cid.getNat
  let (ks,cs) := tables word.getNat
  let radix := 2^ks.size
  for i in [:streams.size] do
    let key := id ++ "node" ++ toString (first.getNat + i)
    let code ← digits streams[i]!.getString
    let active := code % radix
    let a := hex active
    let z := code / radix
    let hdr := "theorem color" ++ key ++ " (F : Nat → Prop) (lin : Linear 13 F)\n    (inv : Inv F active" ++ id ++
      " " ++ a ++ ") : Colourable 13 13 F := by\n\n"
    if z % 2 == 0 then
      let fuel := z / 2 % 256
      let v ← restore ks cs active fuel (z / 512)
      emit ("private def packed" ++ key ++ " : Nat := " ++ hex v)
      emit (hdr ++ "  exact accepted_sound lin tab" ++ id ++ " (decode " ++ toString fuel ++
        " packed" ++ key ++ ").1 _ inv (by decide +kernel)")
    else
      let pivot := z / 2 % 256
      unless pivot < ks.size do throwError "bad external pivot"
      let p := toString pivot
      let y := toString (z / 512 / 16384)
      let n := toString (z / 512 % 16384)
      emit (hdr ++ "  apply colorBitSplit lin tab" ++ id ++ " " ++ p ++ " (by decide) inv\n" ++
        "  · have h : " ++ a ++ " &&& row width" ++ id ++ " keeps" ++ id ++ " " ++ p ++ " =\n        " ++
        hex (active &&& ks[pivot]!) ++ " := by decide +kernel\n    rw [h]\n    exact color" ++ id ++ "node" ++ y ++ " F lin\n" ++
        "  · have h : drop " ++ a ++ " " ++ p ++ " = " ++ hex (without active pivot) ++
        " := by decide +kernel\n    rw [h]\n    exact color" ++ id ++ "node" ++ n ++ " F lin")
end MixedColorDecoder

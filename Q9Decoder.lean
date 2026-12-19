module
public meta import Lean
public meta section
namespace Q9Decoder
open Lean Elab Command

def emit (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .error msg => throwError "generated command: {msg}"
  | .ok stx => elabCommand stx

elab "q9db " idx:num packed:num : command => do
  let mut z := packed.getNat
  let mut b := 0
  for i in [:64] do
    let size := z % 256
    z := z / 256
    for _ in [:size] do
      b := b ||| (1 <<< (256*i + z%256))
      z := z / 256
  unless z == 0 do throwError "excess database bytes"
  emit ("def b" ++ toString idx.getNat ++ " : Nat := " ++ toString b)

def lookupDB (env : Environment) (ns : Name) (i : Nat) : CommandElabM (Nat × Nat) := do
  let key := Name.str ns ("b" ++ toString (i / 64))
  let some decl := env.find? key | throwError "missing {key}"
  let some e := decl.value? | throwError "unexposed {key}"
  let e := e.consumeMData
  let raw := if e.isAppOfArity ``OfNat.ofNat 3 then e.getAppArgs[1]! else e
  let some b := raw.consumeMData.rawNatLit? | throwError "not a numeral: {key}"
  let z := b >>> (256 * (i % 64))
  return (z % 2^128, z / 2^128 % 2^128)

def digit (c : Char) : CommandElabM Nat := do
  let i := c.toNat
  if 48 ≤ i && i < 58 then return i-48
  if 65 ≤ i && i < 91 then return i-55
  if 97 ≤ i && i < 123 then return i-61
  if i == 43 then return 62
  if i == 47 then return 63
  throwError "invalid symbol"

elab "q9batch " idx:num start:num text:str : command => do
  let env ← getEnv
  let ns ← getCurrNamespace
  let chars ← text.getString.toList.mapM digit
  let codes := chars.toArray
  let mut atPos := 0
  let mut i := start.getNat
  let mut refs : Array Nat := #[]
  let mut values := #[]
  let mut a := 0
  let mut b := 0
  let mut tape := 0
  let mut shift := 0
  for _ in [:codes.size] do
    if atPos == codes.size then break
    let c := codes[atPos]!
    atPos := atPos+1
    let mut group := #[]
    if c == 56 then
      group := group.push 0
    else
      unless atPos < codes.size do throwError "truncated reference"
      let v := codes[atPos]!
      atPos := atPos+1
      if c < 32 then
        group := group.push (64*c+v+1)
      else if c < 36 then
        let d := (c-32)*64+v
        unless d < i do throwError "invalid delta"
        group := group.push (i-d)
      else
        unless atPos < codes.size do throwError "truncated code"
        let u := 64*v+codes[atPos]!
        atPos := atPos+1
        if c < 56 then
          group := group.push ((c-36)*4096+u+1)
        else
          unless u < refs.size do throwError "invalid copy"
          let k := refs.size-1-u
          unless k+c-55 ≤ refs.size do throwError "overlapping copy"
          for j in [:c-55] do group := group.push refs[k+j]!
    for r in group do
      refs := refs.push r
      if r == 0 then
        unless shift > 0 do throwError "empty trace"
        values := values.push (toString tape)
        shift := 0
        tape := 0
        i := i+1
      else
        if shift == 0 then
          let p ← lookupDB env ns i
          a := p.1
          b := p.2
        let j := r-1
        unless j < i do throwError "forward reference"
        let (x,y) ← lookupDB env ns j
        let u := x - (x &&& a)
        let v := y - (y &&& b)
        let w := u ||| v
        unless u == 0 || v == 0 do throwError "nonunit signs"
        unless (w &&& (w-1)) == 0 do throwError "nonunit clause"
        let tag := if w == 0 then 1 else w.log2*2 + (if u == 0 then 0 else 1)
        tape := tape ||| (((j <<< 9) + tag) <<< shift)
        shift := shift+32
        a := a ||| v
        b := b ||| u
  unless shift == 0 do throwError "unterminated trace"
  emit ("def batch" ++ toString idx.getNat ++ " : List Nat := [" ++ String.intercalate "," values.toList ++ "]")
end Q9Decoder

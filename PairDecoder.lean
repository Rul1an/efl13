module
public meta import Lean
public meta section
namespace PairDecoder
open Lean Elab Command

def digits (p : Nat) : List Nat := Id.run do
  let mut z := p
  let mut a := #[]
  for _ in [:p.log2/13+1] do
    if z == 0 then break
    a := a.push (z%8192)
    z := z/8192
  return a.toList

def small : List Nat := (List.range 8192).filter fun m =>
  let t := m &&& (m-1)
  let u := t &&& (t-1)
  t != 0 && u &&& (u-1) == 0

def nums (xs : List Nat) := String.intercalate "," (xs.map toString)
def lit (xs : List Nat) := "(eflNums% \"" ++ nums xs ++ "\")"
def rows (ms : List Nat) (v : Nat) : CommandElabM (String × Nat) := do
  let extra := small.filter fun a => ms.all fun m =>
    let t := m &&& a
    t &&& (t-1) == 0
  let mut pool := (ms ++ extra).mergeSort
  let mut z := v / (2^52)
  let mut groups := #[]
  let mut b := 0
  for i in [:13] do
    let mut row := #[]
    for _ in [:v / 16^i % 16] do
      if pool.isEmpty then throwError "empty palette"
      let k := z % pool.length
      z := z / pool.length
      let a := pool[k]!
      row := row.push a
      b := b ||| (1 <<< a)
      pool := pool.eraseIdx k
    groups := groups.push (nums row.toList)
  unless pool.isEmpty && z == 0 do throwError "invalid rank"
  return (String.intercalate "|" groups.toList, b)

def emit (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .error msg => throwError "generated command: {msg}"
  | .ok stx => elabCommand stx

def branch (ms : List Nat) (ex : String) (v : Nat) : CommandElabM String := do
  let x := v % 16
  let y := v / 16 % 16
  let mut z := v / 256
  let mut cases := #[]
  let mut masks := #[]
  for _ in [:v.log2 / 34 + 1] do
    if z == 0 then break
    let m := z % 8192
    let k := z / 8192 % 1048576
    let rename := z / 8589934592 % 2
    z := z / 17179869184
    let mut child := "n" ++ toString k
    if rename == 1 then
      let w := z % (2^52)
      let c := z / (2^52) % 64
      let l := z / (2^58) % 64
      let dst := digits (z / (2^64) % (2^(13*l))) ++ ms.drop (ms.length-c)
      z := z / (2^(64+13*l))
      child := "(EFLSnel.hernoem (dst:=" ++ lit dst ++ ") " ++ toString w ++ " (by decide +kernel) " ++ child ++ ")"
    masks := masks.push m
    cases := cases.push ("(Inline.nextCase (a:=" ++ toString m ++ ") " ++ child ++ " ")
  let body := cases.foldr (fun a s => a ++ s ++ ")") "Inline.stop"
  -- Snelle weg: geen bekende lijn bevat al beide spilpunten. Anders de oude controle.
  if ms.all fun m => !(m.testBit x && m.testBit y) then
    return "EFLSnel.vertak (ls:=" ++ lit masks.toList ++ ") " ++ ex ++ " EFLSnel.v" ++ toString x ++
      " EFLSnel.v" ++ toString y ++ " (by decide +kernel) " ++ body
  return "Done.branch " ++ toString x ++ " " ++ toString y ++ " " ++ lit masks.toList ++
    " (Inline.slot " ++ ex ++ " EFLPairSlotTable.c" ++ toString x ++ "_" ++ toString y ++ " (by decide +kernel)) " ++ body

elab "pairBlock " first:num args:num* : command => do
  let mut next := first.getNat
  let mut data : Array (List Nat) := #[[]]
  unless args.size % 3 == 0 do throwError "truncated block"
  for i in [:args.size/3] do
    let r := args[3*i]!.getNat
    let front := digits args[3*i+1]!.getNat
    let v := args[3*i+2]!.getNat
    let some back := data[r]? | throwError "forward reference"
    let ms := front ++ back
    let name := fun k => toString first.getNat ++ "_" ++ toString k
    let ex := front.foldr (fun m s => "(EFLWordCover.cons EFLMaskTable.c" ++ toString m ++ " " ++ s ++ ")")
      (if r == 0 then "EFLWordCover.empty" else "e" ++ name (r-1))
    if v == 0 then
      let id := name (data.size-1)
      let bits := front.foldr (fun m s => "(EFLMaskTable.b" ++ toString m ++ " ||| " ++ s ++ ")")
        (if r == 0 then "0" else "b" ++ name (r-1))
      emit ("def b" ++ id ++ " : Nat := " ++ bits)
      emit ("theorem e" ++ id ++ " : Excludes " ++ lit ms ++ " b" ++ id ++ " := " ++ ex)
      data := data.push ms
    else
      let body ← if v % 2 == 0 then branch ms ex (v/2) else do
        let (g,p) ← rows ms (v/2)
        pure ("EFLSnel.blad_done " ++ ex ++ " (eflRows% \"" ++ g ++ "\") " ++ toString p ++ " (by decide +kernel)")
      emit ("theorem n" ++ toString next ++ " : Done " ++ lit ms ++ " := " ++ body)
      next := next + 1
end PairDecoder

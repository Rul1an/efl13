module
public meta import Lean
public meta section
namespace CrossMasks
open Lean Elab Command

def sendDecl (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .error msg => throwError "generated command: {msg}"
  | .ok stx => elabCommand stx

def loadBank (ix width n extra count : Nat) : CommandElabM (Array (Array Nat)) := do
  unless width ≤ 512 && n+extra ≤ width && count ≤ 128 do throwError "bad dimensions"
  let env ← getEnv
  let ns := Name.str (Name.mkSimple "CrossStorage") ("S" ++ toString ix)
  let mut bank := #[]
  for j in [:count] do
    let key := Name.str ns ("p" ++ toString j)
    let some decl := env.find? key | throwError "missing {key}"
    let some e := decl.value? | throwError "unexposed {key}"
    let e := e.consumeMData
    let raw := if e.isAppOfArity ``OfNat.ofNat 3 then e.getAppArgs[1]! else e
    let some v := raw.consumeMData.rawNatLit? | throwError "not a numeral: {key}"
    let mut row := #[]
    for k in [:4] do
      let x := (v >>> (width*k)) % (2^width)
      let low := x % (2^n)
      row := row.push (low ||| ((x >>> (width-extra)) <<< n))
    bank := bank.push row
  return bank

def mask (bank : Array (Array Nat)) (n : Nat) (ids : Array Nat) : Nat := Id.run do
  let mut good := (2^n - 1 : Nat)
  for i in [:ids.size] do
    let x := bank[ids[i]!]!
    for j in [:i] do
      let y := bank[ids[j]!]!
      let d := ((x[0]! ^^^ y[0]!) ||| (x[1]! ^^^ y[1]!)) ||| ((x[2]! ^^^ y[2]!) ||| (x[3]! ^^^ y[3]!))
      good := good &&& d
  return good

elab "crossRows " ix:num width:num cols:num last:num args:num* : command => do
  let n := cols.getNat
  let first := last.getNat
  let bank ← loadBank ix.getNat width.getNat n 0 (first+20)
  let tags := args.map (fun k => k.getNat)
  unless tags.size ≤ 64 && tags.all (fun a => decide (a / 2048 < first)) do throwError "bad edge"
  let mut rows := #[]
  let mut row := #[]
  for i in [:tags.size] do
    let x := tags[i]! % 2048
    for j in [i+1:tags.size] do
      let y := tags[j]! % 2048
      if x &&& y != 0 then continue
      for k in [j+1:tags.size] do
        let z := tags[k]! % 2048
        if (x ||| y) &&& z != 0 then continue
        let used := x ||| y ||| z
        let mut left := #[tags[i]! / 2048, tags[j]! / 2048, tags[k]! / 2048]
        let mut right := left
        for p in [:10] do
          unless used.testBit p do
            left := left.push (first+p)
            right := right.push (first+10+p)
        let v := (mask bank n right <<< n) ||| mask bank n left
        row := row.push (toString v)
        if row.size == 32 then
          rows := rows.push ("[" ++ String.intercalate "," row.toList ++ "]")
          row := #[]
  unless row.isEmpty do rows := rows.push ("[" ++ String.intercalate "," row.toList ++ "]")
  sendDecl ("def masks : List (List Nat) := [" ++ String.intercalate "," rows.toList ++ "]")

elab "crossTints " ix:num width:num cols:num extra:num count:num : command => do
  let bank ← loadBank ix.getNat width.getNat cols.getNat extra.getNat count.getNat
  for i in [:bank.size] do
    let row := String.intercalate "," (bank[i]!.toList.map toString)
    sendDecl ("def c" ++ toString i ++ " : Tint := ⟨" ++ row ++ "⟩")
end CrossMasks

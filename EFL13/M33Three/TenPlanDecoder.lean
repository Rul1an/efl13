module
public meta import EFL13.M33Three.TenDecoder
public meta section
namespace TenDecoder
open Lean Elab Command

def nums (xs : Array Nat) (sep : String := ", ") :=
  String.intercalate sep (xs.toList.map toString)

def badSet (base : Array Nat) (x : Nat) (fixed : Bool) : Nat := Id.run do
  let mut out := 0
  for i in [:base.size] do
    let y := base[i]!
    let a := x &&& y
    if a != 0 && (if fixed then x != y else a != y) then out := out + (1 <<< i)
  return out

/-- Each plan gives one colour word for the base and one for the candidate
triples. Rebuild the original tables, classes and proof commands in order. -/
elab "tenPlans " xcode:num bcode:num args:num* : command => do
  unless xcode.getNat > 0 && bcode.getNat > 0 && args.size > 0 && args.size % 2 == 0 do
    throwError "bad plan header"
  let xs := masks xcode.getNat
  let base := masks bcode.getNat
  let baseText := "[" ++ nums base ++ "]"
  let n := toString xs.size
  let count := args.size / 2
  let words := (Array.range count).map fun i => args[2*i+1]!.getNat
  let cols := columns xs.size words
  grid 2 (count+1) xs cols
  emit ("def baseFast : List Nat := " ++ baseText)
  let fixed := base.map fun x => badSet base x true
  let extra := xs.map fun x => badSet base x false
  emit ("def forbidden : FastPalette.Table := ⟨#[" ++ nums fixed ++ "],#[" ++ nums extra ++ "]⟩")
  emit "theorem certified : FastPalette.cert core baseFast xs forbidden=true := by decide +kernel"
  let mut names : Array String := #[]
  let mut ink : Array String := #[]
  for k in [:(count+7)/8] do
    let i := 8*k
    let idx := toString i
    let title := "ps" ++ idx
    names := names.push title
    let mut plans : Array String := #[]
    let mut inputs : Array String := #[]
    for j in [i:min (i+8) count] do
      let a := args[2*j]!.getNat
      let b := words[j]!
      let mut groups : Array Nat := Array.replicate 13 0
      for r in [:base.size] do
        let c := (a >>> (4*r)) % 16
        unless c < 13 do throwError "bad base colour"
        groups := groups.modify c (· + (1 <<< r))
      let pair := "(" ++ toString a ++ "," ++ toString b ++ ")"
      ink := ink.push pair
      plans := plans.push ("plan " ++ baseText ++ " " ++ n ++ " " ++ toString a ++ " " ++ toString b)
      inputs := inputs.push ("(" ++ pair ++ ",#[" ++ nums groups ++ "])")
    emit ("def " ++ title ++ " : List Plan := [" ++ String.intercalate ",\n" plans.toList ++ "]")
    emit ("private def input" ++ idx ++ " : List (Ink × Array Nat) := [" ++ String.intercalate ",\n" inputs.toList ++ "]")
    emit ("theorem " ++ title ++ "_ok : " ++ title ++ ".all (valid core xs)=true := FastPalette.many certified input" ++ idx ++ " (FastPalette.fits_of_quick (by decide +kernel))")
  emit ("def plans := " ++ String.intercalate " ++ " names.toList)
  emit ("theorem valid_plans : plans.all (valid core xs)=true := by simp [plans," ++
    String.intercalate "," (names.toList.map (· ++ "_ok")) ++ "]")
  emit ("def ink : List Ink := [" ++ String.intercalate "," ink.toList ++ "]")
  emit ("theorem inkPin : plans=ink.map (draw baseFast " ++ n ++ ") := rfl")
  let entries := cols.toList.map fun c => "⟨" ++ nums c "," ++ "⟩"
  emit ("def fastCols : Array Planes := #[" ++ String.intercalate "," entries ++ "]")
end TenDecoder

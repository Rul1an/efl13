module
public meta import Q9Decoder
public meta section
namespace Q9Decoder
open Lean Elab Command

def partsOf (z width : Nat) : Array Nat := Id.run do
  let mut acc := #[]
  let mut x := z
  for _ in [:z.log2 / width + 1] do
    if x == 0 then break
    acc := acc.push (x % (2^width))
    x := x / (2^width)
  return acc

elab "q9pal " idx:num kind:num cs:num ws:num rs:num ls:num : command => do
  let n := toString idx.getNat
  let mut body := "def c" ++ n ++ " (a : ℕ) : Shade :=\n"
  for u in partsOf cs.getNat 13 do
    body := body ++ "  if a == " ++ toString (u / 16) ++ " then " ++ toString (u % 16) ++ " else\n"
  emit (body ++ "  0")
  let mut w := ws.getNat
  let mut cells := #[]
  let mut boards := "def w" ++ n ++ " : Fin 4 → Board := fun i =>\n"
  for i in [:4] do
    let size := w % 16
    w := w / 16
    let mut pairs := #[]
    for _ in [:size] do
      pairs := pairs.push ("(" ++ toString (w / 16 % 16) ++ "," ++ toString (w % 16) ++ ")")
      w := w / 256
    cells := cells.push ("[" ++ String.intercalate "," pairs.toList ++ "]")
    boards := boards ++ "  if i = " ++ toString i ++ " then {" ++ String.intercalate "," pairs.toList ++ "} else\n"
  unless w == 0 && kind.getNat < 4 do throwError "bad board"
  emit (boards ++ "  ∅")
  let goal := if kind.getNat ≥ 2 then "Pack5.OK" else "OK"
  let roots := String.intercalate ", " ((partsOf rs.getNat 9).toList.map toString)
  let links := String.intercalate ", " ((partsOf ls.getNat 18).toList.map fun r =>
    "(" ++ toString (r / 512) ++ ", " ++ toString (r % 512) ++ ")")
  if kind.getNat < 2 then
    -- snelle controle: zie EFL13.M33Three.QuadNineFastPal
    let inks := String.intercalate "," ((partsOf cs.getNat 13).toList.map fun u =>
      "(" ++ toString (u / 16) ++ "," ++ toString (u % 16) ++ ")")
    emit ("theorem ok" ++ n ++ " : " ++ goal ++ " [" ++ roots ++ "] [" ++ links ++ "] c" ++ n ++ " w" ++ n ++
      " :=\n  EFL13M33Three.QuadNine.FastPal." ++ (if kind.getNat == 0 then "sound6" else "soundShort") ++
      " (L := [" ++ inks ++ "])" ++ String.join ((List.range 4).map fun i =>
        " (l" ++ toString i ++ " := " ++ cells[i]! ++ ")") ++ " (by decide +kernel)")
    return
  let holes := String.intercalate "," (List.replicate (6 + kind.getNat % 2) "?_")
  emit ("theorem ok" ++ n ++ " : " ++ goal ++ " [" ++ roots ++ "] [" ++ links ++ "] c" ++ n ++ " w" ++ n ++
    " := by\n  unfold " ++ goal ++ "\n  simp only [← List.mem_toFinset]\n  refine ⟨" ++ holes ++ "⟩ <;> decide +kernel")
end Q9Decoder

module
public import EFL13.M33Three.CycleWordDomain
public import EFL13.M33Three.FreeColour
@[expose] public section

namespace EFL13M33Three.SixCycles.WordOrder
open EFL13M33Stars
abbrev Witness := Word × Nat
def groups (ms : List Nat) (w : Nat) := (List.range 12).map fun c =>
  (ms.zipIdx.filter (fun m => ((w >>> (4*m.2)) &&& 15) == c)).map Prod.fst

def accepted (four : Bool) (e : Witness) :=
  let ms := whole (spec four e.1)
  FreeColour.check ms (groups ms e.2) 12

theorem branch_colour {four : Bool} {p : Word} {rows : List Witness}
    (exactList : rows.map Prod.fst = branch four p) (checks : rows.all (accepted four) = true)
    {w : Word} (hw : w ∈ branch four p) : EFLCritical.Colorable (decoded (whole (spec four w))) 12 := by
  rw [← exactList] at hw
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
  exact FreeColour.certified (List.all_eq_true.mp checks e he)
end EFL13M33Three.SixCycles.WordOrder

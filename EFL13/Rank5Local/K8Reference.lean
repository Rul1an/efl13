module
public import EFL13.Rank5Local.K8AnchorAction
@[expose] public section

namespace EFLK8Reference
open EFLK8Transport EFLK8AnchorAction EFLK8Rows EFLK8Packing

def anchorAt (p : Nat) (a : Fin 4) : Fin 4 := Fin.ofNat 4 (p >>> (2*a.val))

def targetRows (p : Nat) (dst : List Nat) :=
  List.ofFn (fun a : Fin 4 => dst[(anchorAt p a).val]?.getD 0)

/-- Source outside vertices map to target vertices. Source anchor a maps to target anchor σ(a). -/
theorem reuse (src dst : List Nat) (v a : Nat) (ok : Admissible src) (len : dst.length = 4)
    (vi : Function.Injective (vertexAt v)) (ai : Function.Injective (anchorAt a))
    (rows : move v src = targetRows a dst) (color : EFL13Completion.Colorable (family dst)) :
    EFL13Completion.Colorable (family src) := by
  apply colour_of_move v vi ok
  rw [rows]
  exact color_anchors (asPerm _ ai) len color

end EFLK8Reference

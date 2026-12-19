module
public import EFL13.M33Three.ReciprocalTwoBatchLongJoint5
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint
open Finset LL NineRows OrbitRows Walk8
open EFL13Geometry (Family Linear)
open EFLOuter (mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option autoImplicit false

def clear (r : Rep) := r.all fun a => r.all fun b =>
  (a == b) || decide (EFLTree.overlap 13 a b ≤ 1)

theorem clear_sound {r : Rep} {T : Family} (ls : Stripe3.Listed T r)
    (ok : clear r = true) : Linear T := by
  have inside {L : Line} (h : L ∈ T) : mask L ∈ r := by
    rw [← List.mem_toFinset, ← show T.image mask = r.toFinset from ls]
    exact mem_image_of_mem mask h
  intro L l M m diff
  have q := List.all_eq_true.mp (List.all_eq_true.mp ok _ (inside l)) _ (inside m)
  rcases Bool.or_eq_true_iff.mp q with eq|small
  · exact (diff (mask_injective (eq_of_beq eq))).elim
  rw [← EFLMask.overlap_mask]
  exact of_decide_eq_true small

theorem clearFive : lev5.all clear = true := by decide +kernel
theorem listedFive : lev5.all OddFour.Cells.Pilot4.fastBase = true := by decide +kernel
theorem reject : clear [7,11] = false := by decide +kernel

theorem layerFive (banks : ∀ t ∈ lev5, Bank (base t)) : LayerBank lev5 := by
  intro t ht T ls _
  have ok := List.all_eq_true.mp clearFive _ ht
  have ref := OddFour.Cells.Pilot4.listedFast (List.all_eq_true.mp listedFive _ ht)
  have eq : T = base t := image_injective mask_injective
    ((show T.image mask = t.toFinset from ls).trans
      (show (base t).image mask = t.toFinset from ref.1).symm)
  refine ⟨clear_sound ls ok,?_⟩
  rw [eq]
  exact banks t ht

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint

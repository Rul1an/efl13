module
public import EFL13.M33Three.ReciprocalTwoBatchLongPairLayer5
public import EFL13.M33Three.ReciprocalTwoBatchFiveBanks
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint
open Finset LL NineRows OrbitRows Walk8
open EFLOuter (mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option autoImplicit false

theorem clearThree : c3.all clear = true := by decide +kernel
theorem listedThree : c3.all OddFour.Cells.Pilot4.fastBase = true := by decide +kernel

theorem combineThree
    (h0 : Table (base [14, 352, 400]))
    (h1 : Table (base [152, 352, 388]))
    (h2 : Table (base [200, 336, 416]))
    (h3 : Table (base [268, 352, 400])) : LongTables c3 := by
  intro t ht T ls _
  have ok := List.all_eq_true.mp clearThree _ ht
  have ref := OddFour.Cells.Pilot4.listedFast (List.all_eq_true.mp listedThree _ ht)
  have eq : T = base t := image_injective mask_injective
    ((show T.image mask = t.toFinset from ls).trans
      (show (base t).image mask = t.toFinset from ref.1).symm)
  refine ⟨clear_sound ls ok,?_⟩
  rw [eq]
  rw [smallLists.2.1] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint

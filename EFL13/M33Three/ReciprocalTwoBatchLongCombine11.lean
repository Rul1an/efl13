module
public import EFL13.M33Three.ReciprocalTwoBatchLongPairLayer5
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint
open Finset LL NineRows OrbitRows Walk8
open EFLOuter (mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option autoImplicit false

theorem clearFour : lev4.all clear = true := by decide +kernel
theorem listedFour : lev4.all OddFour.Cells.Pilot4.fastBase = true := by decide +kernel

theorem pairLayerFour (banks : ∀ t ∈ lev4, PairBank (base t)) : PairLayer lev4 := by
  intro t ht T ls _
  have ok := List.all_eq_true.mp clearFour _ ht
  have ref := OddFour.Cells.Pilot4.listedFast (List.all_eq_true.mp listedFour _ ht)
  have eq : T = base t := image_injective mask_injective
    ((show T.image mask = t.toFinset from ls).trans
      (show (base t).image mask = t.toFinset from ref.1).symm)
  refine ⟨clear_sound ls ok,?_⟩
  rw [eq]
  exact banks t ht

theorem combine11
    (h0 : PairBank (base [7, 200, 336, 416]))
    (h1 : PairBank (base [38, 224, 328, 400]))
    (h2 : PairBank (base [67, 140, 304, 448]))
    (h3 : PairBank (base [76, 131, 352, 400]))
    (h4 : PairBank (base [88, 168, 352, 400]))
    (h5 : PairBank (base [98, 168, 336, 388]))
    (h6 : PairBank (base [131, 304, 328, 388]))
    (h7 : PairBank (base [176, 196, 296, 336]))
    (h8 : PairBank (base [194, 268, 336, 416]))
    (h9 : PairBank (base [224, 292, 328, 400]))
    (h10 : PairBank (base [259, 268, 352, 400])) : LongTables lev4 := by
  apply pairTables
  apply pairLayerFour
  intro t ht
  simp only [lev4,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint

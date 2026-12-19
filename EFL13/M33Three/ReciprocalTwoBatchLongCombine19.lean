module
public import EFL13.M33Three.ReciprocalTwoBatchLongPairLayer5
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint
open LL Finset Walk8 NineRows OrbitRows
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

theorem combine19
    (h0 : PairBank (base [7, 88, 168, 352, 400]))
    (h1 : PairBank (base [11, 56, 196, 336, 416]))
    (h2 : PairBank (base [14, 176, 196, 296, 336]))
    (h3 : PairBank (base [25, 112, 162, 324, 392]))
    (h4 : PairBank (base [28, 224, 304, 321, 386]))
    (h5 : PairBank (base [49, 76, 138, 352, 400]))
    (h6 : PairBank (base [56, 196, 266, 336, 416]))
    (h7 : PairBank (base [56, 196, 268, 336, 416]))
    (h8 : PairBank (base [84, 168, 304, 321, 386]))
    (h9 : PairBank (base [100, 152, 259, 336, 416]))
    (h10 : PairBank (base [131, 224, 296, 336, 388]))
    (h11 : PairBank (base [148, 224, 296, 336, 386]))
    (h12 : PairBank (base [152, 224, 296, 336, 388]))
    (h13 : PairBank (base [162, 196, 296, 336, 385]))
    (h14 : PairBank (base [176, 200, 259, 292, 336]))
    (h15 : PairBank (base [176, 200, 262, 296, 336]))
    (h16 : PairBank (base [176, 200, 274, 292, 321]))
    (h17 : PairBank (base [176, 200, 280, 292, 322]))
    (h18 : PairBank (base [224, 259, 292, 328, 400])) :
    LongTables lev5 ∧ ThirdFull := by
  apply bothFive
  intro t ht
  simp only [lev5,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint

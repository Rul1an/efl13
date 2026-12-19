module
public import EFL13.M30Mixed.Plan
@[expose] public section
namespace EFLM32Double.Case2829
open EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def edges : List Nat := [513, 1026, 1028, 2050, 2052, 3072, 4098, 4100, 4104, 4112, 5120, 6144]
theorem c0 : Sol (edges ++ [39, 568]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3111,[39, 3072]),(568,[568])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c1 : Sol (edges ++ [43, 564]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1071,[43, 1028]),(564,[564])],[(0, 9), (1, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c2 : Sol (edges ++ [45, 562]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1071,[45, 1026]),(562,[562])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c3 : Sol (edges ++ [51, 556]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1079,[51, 1028]),(556,[556])],[(0, 9), (1, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c4 : Sol (edges ++ [53, 554]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1079,[53, 1026]),(554,[554])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c5 : Sol (edges ++ [57, 550]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3135,[57, 1026, 2052]),(4654,[550, 4104])],[(0, 9), (2, 10), (1, 11), (10, 11), (1, 12), (2, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c6 : Sol (edges ++ [71, 600]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3143,[71, 3072]),(600,[600])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c7 : Sol (edges ++ [75, 596]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1103,[75, 1028]),(596,[596])],[(0, 9), (1, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c8 : Sol (edges ++ [77, 594]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1103,[77, 1026]),(594,[594])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c9 : Sol (edges ++ [83, 588]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1111,[83, 1028]),(588,[588])],[(0, 9), (1, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c10 : Sol (edges ++ [85, 586]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1111,[85, 1026]),(586,[586])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c11 : Sol (edges ++ [89, 582]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3167,[89, 1026, 2052]),(4686,[582, 4104])],[(0, 9), (2, 10), (1, 11), (10, 11), (1, 12), (2, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c12 : Sol (edges ++ [135, 664]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3207,[135, 3072]),(664,[664])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c13 : Sol (edges ++ [139, 660]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1167,[139, 1028]),(660,[660])],[(0, 9), (1, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c14 : Sol (edges ++ [141, 658]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1167,[141, 1026]),(658,[658])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c15 : Sol (edges ++ [147, 652]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1175,[147, 1028]),(652,[652])],[(0, 9), (1, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c16 : Sol (edges ++ [149, 650]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1175,[149, 1026]),(650,[650])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c17 : Sol (edges ++ [153, 646]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3231,[153, 1026, 2052]),(4750,[646, 4104])],[(0, 9), (2, 10), (1, 11), (10, 11), (1, 12), (2, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c18 : Sol (edges ++ [263, 792]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3335,[263, 3072]),(792,[792])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c19 : Sol (edges ++ [267, 788]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1295,[267, 1028]),(788,[788])],[(0, 9), (1, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c20 : Sol (edges ++ [269, 786]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1295,[269, 1026]),(786,[786])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c21 : Sol (edges ++ [275, 780]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1303,[275, 1028]),(780,[780])],[(0, 9), (1, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c22 : Sol (edges ++ [277, 778]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1303,[277, 1026]),(778,[778])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c23 : Sol (edges ++ [281, 774]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3359,[281, 1026, 2052]),(4878,[774, 4104])],[(0, 9), (2, 10), (1, 11), (10, 11), (1, 12), (2, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
def pairs : List (List Nat) := [[39, 568], [43, 564], [45, 562], [51, 556], [53, 554], [57, 550], [71, 600], [75, 596], [77, 594], [83, 588], [85, 586], [89, 582], [135, 664], [139, 660], [141, 658], [147, 652], [149, 650], [153, 646], [263, 792], [267, 788], [269, 786], [275, 780], [277, 778], [281, 774]]
theorem checked : ∀ q ∈ pairs, Sol (edges ++ q) := by
  unfold pairs
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,True.intro⟩
end EFLM32Double.Case2829

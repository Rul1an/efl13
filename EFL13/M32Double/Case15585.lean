module
public import EFL13.M30Mixed.Plan
@[expose] public section
namespace EFLM32Double.Case15585
open EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def edges : List Nat := [257, 514, 1028, 1032, 1040, 2052, 2056, 2064, 4100, 4104, 5120, 6144]
theorem c0 : Sol (edges ++ [23, 792]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(23,[23]),(792,[792])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c1 : Sol (edges ++ [27, 788]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27,[27]),(788,[788])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c2 : Sol (edges ++ [39, 808]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1071,[39, 1032]),(808,[808])],[(0, 8), (1, 9), (2, 10), (4, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c3 : Sol (edges ++ [43, 804]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1071,[43, 1028]),(804,[804])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c4 : Sol (edges ++ [71, 840]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1103,[71, 1032]),(840,[840])],[(0, 8), (1, 9), (2, 10), (4, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c5 : Sol (edges ++ [75, 836]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1103,[75, 1028]),(836,[836])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c6 : Sol (edges ++ [135, 904]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1167,[135, 1032]),(904,[904])],[(0, 8), (1, 9), (2, 10), (4, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c7 : Sol (edges ++ [139, 900]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1167,[139, 1028]),(900,[900])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c8 : Sol (edges ++ [278, 537]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(278,[278]),(537,[537])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c9 : Sol (edges ++ [282, 533]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(282,[282]),(533,[533])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c10 : Sol (edges ++ [294, 553]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1326,[294, 1032]),(553,[553])],[(0, 8), (1, 9), (2, 10), (4, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c11 : Sol (edges ++ [298, 549]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1326,[298, 1028]),(549,[549])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c12 : Sol (edges ++ [326, 585]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1358,[326, 1032]),(585,[585])],[(0, 8), (1, 9), (2, 10), (4, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c13 : Sol (edges ++ [330, 581]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1358,[330, 1028]),(581,[581])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c14 : Sol (edges ++ [390, 649]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1422,[390, 1032]),(649,[649])],[(0, 8), (1, 9), (2, 10), (4, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c15 : Sol (edges ++ [394, 645]) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1422,[394, 1028]),(645,[645])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
def pairs : List (List Nat) := [[23, 792], [27, 788], [39, 808], [43, 804], [71, 840], [75, 836], [135, 904], [139, 900], [278, 537], [282, 533], [294, 553], [298, 549], [326, 585], [330, 581], [390, 649], [394, 645]]
theorem checked : ∀ q ∈ pairs, Sol (edges ++ q) := by
  unfold pairs
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,True.intro⟩
end EFLM32Double.Case15585

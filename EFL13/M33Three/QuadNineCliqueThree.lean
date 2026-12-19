module
public import EFL13.M33Three.QuadNineNormalRows
public import EFL13.M33Three.QuadNineCliqueCore
@[expose] public section
namespace EFL13M33Three.QuadNine.Clique
open Finset LL NineRows EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
def pack3 (A : Family) : Fin 4 → Family :=
  ![A,{{0,1},{2,3}},{{0,2},{1,3}},{{0,3},{1,2}}]
def GoodThree (A : Family) := Paintable 12 (completion (model (pack3 A)))
def big0 : Family := {{0,1},{2,3},{4,5}}
theorem colors0 : GoodThree big0 := by
  unfold GoodThree
  rw [show model (pack3 big0) = base [7680, 515, 524, 560, 1027, 1036, 2053, 2058, 4105, 4102] by decide +kernel]
  apply exactK (![[65, 4128, 2176, 1280], [66, 260, 4112, 1152], [68, 136, 2064, 1056, 4352], [258, 72, 1040, 2080, 4224], [257, 40, 80, 640], [4102, 129, 24, 96, 2304], [4105, 34, 20, 192, 768], [7680, 33, 18, 132, 320], [2058, 17, 36, 576, 384], [560, 2053, 130, 264, 1088], [524, 1027, 272, 160, 2112], [515, 1036, 144, 288, 4160]])
  unfold ValidK
  decide +kernel
def perm0 := embed ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] (by decide +kernel)
def big1 : Family := {{0,1},{2,4},{3,5}}
theorem colors1 : GoodThree big1 := by
  unfold GoodThree
  rw [show model (pack3 big1) = base [7680, 515, 532, 552, 1027, 1036, 2053, 2058, 4105, 4102] by decide +kernel]
  apply exactK (![[1036, 65, 34, 2064, 4224, 768], [17, 66, 288, 640], [515, 68, 24, 4128, 2176, 1280], [7680, 72, 272, 160], [4105, 132, 80, 2304], [532, 2058, 96, 384], [1027, 264, 48, 192], [129, 18, 2080, 320], [130, 36, 1040, 576, 4352], [33, 260, 136, 4112, 1088], [552, 4102, 257, 2112, 1152], [2053, 258, 144, 1056, 4160]])
  unfold ValidK
  decide +kernel
def perm1 := embed ![0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11, 12] (by decide +kernel)
def big2 : Family := {{0,1},{2,4},{5,6}}
theorem colors2 : GoodThree big2 := by
  unfold GoodThree
  rw [show model (pack3 big2) = base [7680, 515, 532, 608, 1027, 1036, 2053, 2058, 4105, 4102] by decide +kernel]
  apply exactK (![[7680, 129, 260, 40, 80], [65, 130, 1040, 4128, 2304], [34, 132, 2064, 4160, 1280], [4102, 17, 136, 288, 1088], [608, 1027, 264, 144], [532, 4105, 160, 320], [515, 1036, 272, 2080, 192], [2058, 33, 68, 4112, 384], [2053, 258, 72, 1056, 640], [520, 48, 2112, 1152, 4352], [257, 66, 36, 24, 2176], [18, 4224, 768]])
  unfold ValidK
  decide +kernel
def perm2 := embed ![0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11, 12] (by decide +kernel)
def big3 : Family := {{0,4},{1,5},{2,6}}
theorem colors3 : GoodThree big3 := by
  unfold GoodThree
  rw [show model (pack3 big3) = base [7680, 529, 546, 580, 1027, 1036, 2053, 2058, 4105, 4102] by decide +kernel]
  apply exactK (![[129, 4160, 2304], [130, 4112, 2080, 1280], [132, 264, 2064, 4128, 1088], [136, 80, 1056, 768], [260, 144, 96], [4102, 257, 72, 1040, 160], [2053, 258, 520, 48, 192], [7680, 65, 18, 40, 384], [1027, 36, 24, 2112, 640, 4352], [580, 2058, 33, 272, 1152], [546, 4105, 20, 320, 2176], [529, 1036, 66, 288, 4224]])
  unfold ValidK
  decide +kernel
def perm3 := embed ![0, 4, 1, 5, 2, 6, 3, 7, 8, 9, 10, 11, 12] (by decide +kernel)
def big4 : Family := {{0,4},{1,5},{6,7}}
theorem colors4 : GoodThree big4 := by
  unfold GoodThree
  rw [show model (pack3 big4) = base [7680, 529, 546, 704, 1027, 1036, 2053, 2058, 4105, 4102] by decide +kernel]
  apply exactK (![[7680, 257, 66, 132, 48], [33, 258, 20, 72], [18, 260, 136], [264, 80, 160], [65, 130, 40, 272], [1036, 288, 2112, 4224], [529, 4102, 1056, 320, 2176], [1027, 516, 24, 2080, 4160, 384], [2058, 129, 68, 1040, 4128, 768], [704, 4105, 36, 2064, 1280], [520, 4112, 96, 1152, 2304], [546, 2053, 144, 1088, 4352]])
  unfold ValidK
  decide +kernel
def perm4 := embed ![0, 4, 1, 5, 6, 7, 2, 3, 8, 9, 10, 11, 12] (by decide +kernel)
def big5 : Family := {{0,1},{4,5},{6,7}}
theorem colors5 : GoodThree big5 := by
  unfold GoodThree
  rw [show model (pack3 big5) = base [7680, 515, 560, 704, 1027, 1036, 2053, 2058, 4105, 4102] by decide +kernel]
  apply exactK (![[257, 4128, 2176], [258, 4112, 2112], [260, 520, 144, 2080, 4160], [130, 264, 2064, 96], [129, 516, 72, 272, 1056], [4102, 65, 24, 288, 1152], [4105, 34, 132, 1040, 320], [7680, 33, 66, 20, 384], [2058, 17, 36, 1088, 4224, 768], [704, 2053, 18, 40, 1280], [560, 1027, 68, 136, 2304], [515, 1036, 80, 160, 4352]])
  unfold ValidK
  decide +kernel
def perm5 := embed ![0, 1, 4, 5, 6, 7, 2, 3, 8, 9, 10, 11, 12] (by decide +kernel)
def perm6 := embed ![0, 4, 1, 5, 6, 7, 2, 3, 8, 9, 10, 11, 12] (by decide +kernel)
def big6 : Family := {{0,4},{5,6},{7,8}}
theorem colors6 : GoodThree big6 := by
  unfold GoodThree
  rw [show model (pack3 big6) = base [7680, 529, 608, 896, 1027, 1036, 2053, 2058, 4105, 4102] by decide +kernel]
  apply exactK (![[529, 260, 136, 4128, 2112], [33, 18, 68, 264, 1152], [7680, 65, 130, 20, 288], [4102, 24, 160, 320], [1036, 257, 66, 48, 4224], [4105, 36, 80, 2176, 1280], [608, 2053, 144, 4352], [34, 516, 272, 192], [514, 132, 40, 1040, 2304], [129, 258, 520, 2064, 1056, 4160], [1027, 72, 4112, 2080], [896, 2058, 1088]])
  unfold ValidK
  decide +kernel
def perm7 := embed ![0, 4, 5, 6, 7, 8, 1, 2, 3, 9, 10, 11, 12] (by decide +kernel)
theorem fixThree (t : PairState) (h : t ∈ threeTwo) :
    ∃ (σ : Point ↪ Point), firstNine.map σ = firstNine ∧
      (support (base t.2)).map σ = square ∧ GoodThree (send σ (base t.1)) := by
  simp only [threeTwo,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨perm0,by decide +kernel,by decide +kernel,?_⟩
    rw [show send perm0 (base [3, 12, 48]) = big0 by decide +kernel]
    exact colors0
  · refine ⟨perm1,by decide +kernel,by decide +kernel,?_⟩
    rw [show send perm1 (base [3, 12, 48]) = big1 by decide +kernel]
    exact colors1
  · refine ⟨perm2,by decide +kernel,by decide +kernel,?_⟩
    rw [show send perm2 (base [3, 12, 48]) = big2 by decide +kernel]
    exact colors2
  · refine ⟨perm3,by decide +kernel,by decide +kernel,?_⟩
    rw [show send perm3 (base [3, 12, 48]) = big3 by decide +kernel]
    exact colors3
  · refine ⟨perm4,by decide +kernel,by decide +kernel,?_⟩
    rw [show send perm4 (base [3, 12, 48]) = big4 by decide +kernel]
    exact colors4
  · refine ⟨perm5,by decide +kernel,by decide +kernel,?_⟩
    rw [show send perm5 (base [3, 12, 48]) = big5 by decide +kernel]
    exact colors5
  · refine ⟨perm6,by decide +kernel,by decide +kernel,?_⟩
    rw [show send perm6 (base [3, 12, 48]) = big4 by decide +kernel]
    exact colors4
  · refine ⟨perm7,by decide +kernel,by decide +kernel,?_⟩
    rw [show send perm7 (base [3, 12, 48]) = big6 by decide +kernel]
    exact colors6
end EFL13M33Three.QuadNine.Clique

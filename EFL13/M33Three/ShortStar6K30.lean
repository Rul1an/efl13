module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K30
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 2723255856369298155432899060991846137886
theorem blocked : conflict s6_30 ban = true := by decide +kernel
theorem sizes : (table s6_30).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨4911741040171065901370936777810881823502193632613062761115377700458066512829464594872378506026534881242993613635538383457142964224,10⟩
def b0 : List Entry := [(7,1),(25,0),(98,0),(388,0),(552,1),(3584,0),(10,6),(12,5),(18,4),(20,3),(33,2),(36,7),(48,5),(65,7),(68,4),(72,8),(80,9),(129,3),(130,2),(136,7),(144,1),(160,8),(192,6),(257,8),(258,9),(264,4),(272,2),(288,3),(320,5),(513,4),(514,5),(516,2),(528,7),(576,3),(640,9),(768,6),(1025,5),(1026,7),(1028,9),(1032,3),(1040,8),(1056,6),(1088,2),(1152,4),(1280,1),(2049,9),(2050,3),(2052,8),(2056,2),(2064,6),(2080,4),(2112,1),(2176,5),(2304,7)]
theorem ready0 : Ready s6_30 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨2136363660802088646156602823292672043106212910567927522500612213235537784790915866067990058941517421458128501843714596170980392960,10⟩
def b1 : List Entry := [(7,1),(25,0),(98,0),(388,0),(552,1),(3584,0),(10,5),(12,9),(18,4),(20,3),(33,9),(36,5),(48,2),(65,6),(68,7),(72,4),(80,8),(129,2),(130,3),(136,7),(144,5),(160,8),(192,1),(257,8),(258,7),(264,6),(272,9),(288,4),(320,2),(513,4),(514,6),(516,2),(528,7),(576,3),(640,9),(768,5),(1025,7),(1026,9),(1028,8),(1032,2),(1040,6),(1056,3),(1088,5),(1152,4),(1280,1),(2049,5),(2050,2),(2052,4),(2056,8),(2064,1),(2080,7),(2112,9),(2176,6),(2304,3)]
theorem ready1 : Ready s6_30 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1]
theorem ready : ∀ w ∈ books, Ready s6_30 ban w := by
  intro w hw
  simp only [books,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact ready0
  · exact ready1
def tailPoints : List Nat := [1,2,3,4,5,6,7,8,9,10,11]
def first (y : Nat) := ban.testBit (idx (0,y)) || walk ban books 5 (tailPoints.erase y) [(0,y)]
theorem branch1 : first 1 = true := by decide +kernel
theorem branch2 : first 2 = true := by decide +kernel
theorem branch3 : first 3 = true := by decide +kernel
theorem branch4 : first 4 = true := by decide +kernel
theorem branch5 : first 5 = true := by decide +kernel
theorem branch6 : first 6 = true := by decide +kernel
theorem branch7 : first 7 = true := by decide +kernel
theorem branch8 : first 8 = true := by decide +kernel
theorem branch9 : first 9 = true := by decide +kernel
theorem branch10 : first 10 = true := by decide +kernel
theorem branch11 : first 11 = true := by decide +kernel
theorem colour : Solves s6_30 := by
  apply solve blocked ready
  change walk ban books 6 (0::tailPoints) [] = true
  rw [walk]
  apply List.all_eq_true.mpr
  intro y hy
  change first y = true
  simp only [tailPoints,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch1
  · exact branch2
  · exact branch3
  · exact branch4
  · exact branch5
  · exact branch6
  · exact branch7
  · exact branch8
  · exact branch9
  · exact branch10
  · exact branch11
end EFL13M33Three.Seven.Short6K30

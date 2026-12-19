module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K7
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 2723255856369298155211556111316368408606
theorem blocked : conflict s6_7 ban = true := by decide +kernel
theorem sizes : (table s6_7).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨828551685938454362142812710648346356295070685479614497721495046728327048375913486035846948603403494645046376962872523097629523968,10⟩
def b0 : List Entry := [(7,1),(25,2),(42,3),(84,0),(416,0),(3584,0),(12,7),(18,4),(33,5),(36,4),(48,8),(65,3),(66,2),(72,6),(96,9),(129,6),(130,7),(132,8),(136,9),(144,5),(192,1),(257,9),(258,6),(260,5),(264,8),(272,7),(320,4),(513,7),(514,5),(516,3),(520,1),(528,9),(544,6),(576,8),(640,4),(768,2),(1025,8),(1026,9),(1028,6),(1032,4),(1040,1),(1056,7),(1088,5),(1152,2),(1280,3),(2049,4),(2050,8),(2052,9),(2056,5),(2064,6),(2080,2),(2112,7),(2176,3),(2304,1)]
theorem ready0 : Ready s6_7 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨1529842165213152930790619544142134907639060260742973675538986327566762454843562255808839917193335586207474923580674199494354534400,11⟩
def b1 : List Entry := [(7,0),(25,2),(42,1),(84,3),(416,0),(3584,0),(12,4),(18,7),(33,3),(36,10),(48,5),(65,4),(66,5),(72,0),(96,8),(129,5),(130,2),(132,6),(136,10),(144,9),(192,7),(257,7),(258,4),(260,8),(264,9),(272,1),(320,6),(513,6),(514,3),(516,2),(520,7),(528,8),(544,4),(576,9),(640,1),(768,5),(1025,1),(1026,8),(1028,7),(1032,5),(1040,6),(1056,9),(1088,2),(1152,4),(1280,3),(2049,9),(2050,6),(2052,5),(2056,8),(2064,4),(2080,7),(2112,1),(2176,3),(2304,2)]
theorem ready1 : Ready s6_7 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1]
theorem ready : ∀ w ∈ books, Ready s6_7 ban w := by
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
theorem colour : Solves s6_7 := by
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
end EFL13M33Three.Seven.Short6K7

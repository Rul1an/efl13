module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K25
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 2723255856369298154990177176834537832478
theorem blocked : conflict s6_25 ban = true := by decide +kernel
theorem sizes : (table s6_25).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨6327860424961279961336184684568003461879057713302032942504429517167626570246126109639289978394964145164115782859346995460282777600,10⟩
def b0 : List Entry := [(7,1),(25,0),(98,0),(388,0),(168,1),(3584,0),(10,7),(12,3),(18,2),(20,9),(33,2),(36,6),(48,5),(65,9),(68,2),(72,8),(80,4),(129,4),(130,3),(144,7),(192,6),(257,3),(258,5),(264,6),(272,8),(288,4),(320,7),(513,8),(514,4),(516,7),(520,2),(528,6),(544,9),(576,3),(640,5),(768,1),(1025,6),(1026,9),(1028,4),(1032,5),(1040,3),(1056,7),(1088,1),(1152,8),(1280,2),(2049,7),(2050,6),(2052,8),(2056,4),(2064,1),(2080,3),(2112,5),(2176,2),(2304,9)]
theorem ready0 : Ready s6_25 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨961228263098542767669188809406313737321270243861555522928149767711031402403791307007602516305938571546231257899836015024342564864,11⟩
def b1 : List Entry := [(7,1),(25,0),(98,0),(388,0),(168,1),(3584,0),(10,8),(12,4),(18,6),(20,3),(33,10),(36,6),(48,5),(65,2),(68,8),(72,3),(80,7),(129,6),(130,3),(144,4),(192,9),(257,9),(258,2),(264,7),(272,8),(288,4),(320,5),(513,4),(514,5),(516,9),(520,6),(528,2),(544,7),(576,1),(640,8),(768,3),(1025,8),(1026,7),(1028,2),(1032,9),(1040,1),(1056,3),(1088,4),(1152,5),(1280,6),(2049,3),(2050,4),(2052,5),(2056,2),(2064,9),(2080,8),(2112,6),(2176,7),(2304,1)]
theorem ready1 : Ready s6_25 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1]
theorem ready : ∀ w ∈ books, Ready s6_25 ban w := by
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
theorem colour : Solves s6_25 := by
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
end EFL13M33Three.Seven.Short6K25

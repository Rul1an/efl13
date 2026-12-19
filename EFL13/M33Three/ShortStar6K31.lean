module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K31
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 996921001790450087085511142243975198
theorem blocked : conflict s6_31 ban = true := by decide +kernel
theorem sizes : (table s6_31).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨494265431529403899478696857536048121323916567883095047886563521015917431775272014304765195206703365092060830534975710174254780854846909219370886024424205582336,10⟩
def b0 : List Entry := [(7,1),(25,2),(98,2),(388,0),(1544,0),(2592,1),(10,3),(12,8),(18,9),(20,4),(33,8),(36,7),(40,5),(48,0),(65,9),(68,3),(72,7),(80,8),(129,3),(130,4),(136,1),(144,5),(160,9),(192,6),(257,7),(258,5),(264,9),(272,6),(288,4),(320,1),(513,4),(514,7),(516,6),(528,3),(576,5),(640,2),(768,8),(1025,6),(1026,8),(1028,5),(1040,1),(1056,3),(1088,4),(1152,7),(1280,2),(2049,5),(2050,6),(2052,2),(2056,4),(2064,7),(2112,0),(2176,8),(2304,3),(3072,9)]
theorem ready0 : Ready s6_31 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨219673525124179510879420825574812325828270125239490368061263396592371324918243560071376585907938025010227436079317417554219249446747126055025290880557254705152,10⟩
def b1 : List Entry := [(7,1),(25,3),(98,0),(388,0),(1544,0),(2592,1),(10,2),(12,6),(18,6),(20,2),(33,6),(36,8),(40,4),(48,5),(65,2),(68,4),(72,1),(80,7),(129,4),(130,9),(136,7),(144,1),(160,3),(192,8),(257,5),(258,4),(264,9),(272,8),(288,7),(320,3),(513,9),(514,8),(516,7),(528,4),(576,6),(640,5),(768,2),(1025,8),(1026,7),(1028,3),(1040,9),(1056,2),(1088,5),(1152,6),(1280,1),(2049,7),(2050,3),(2052,5),(2056,8),(2064,0),(2112,9),(2176,2),(2304,6),(3072,4)]
theorem ready1 : Ready s6_31 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1]
theorem ready : ∀ w ∈ books, Ready s6_31 ban w := by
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
theorem colour : Solves s6_31 := by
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
end EFL13M33Three.Seven.Short6K31

module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case1
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 2723255856369299968305146635284328267946
theorem blocked : conflict s7_1 ban = true := by decide +kernel
theorem sizes : (table s7_1).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨7150996740403410898194677358145773843507799200717562681113050943138156752147260196592097248428153057777450133511241872267834361856,11⟩
def b0 : List Entry := [(11,0),(84,0),(3584,0),(161,2),(262,2),(56,1),(448,4),(5,8),(12,3),(17,5),(18,7),(34,3),(36,4),(65,1),(66,5),(72,8),(96,6),(130,1),(132,6),(136,5),(144,9),(257,7),(264,6),(272,3),(288,0),(513,6),(514,8),(516,9),(520,2),(528,4),(544,5),(576,3),(640,7),(768,1),(1025,9),(1026,6),(1028,1),(1032,4),(1040,2),(1056,8),(1088,7),(1152,3),(1280,5),(2049,3),(2050,4),(2052,5),(2056,9),(2064,6),(2080,7),(2112,2),(2176,8),(2304,10)]
theorem ready0 : Ready s7_1 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨2439624408596540852700902682090892429786331147750208529726011271283613470276782652947482053883941436175975602784082549022766203904,11⟩
def b1 : List Entry := [(11,0),(84,5),(3584,0),(161,3),(262,1),(56,1),(448,4),(5,4),(12,7),(17,9),(18,8),(34,2),(36,6),(65,8),(66,3),(72,2),(96,7),(130,5),(132,8),(136,6),(144,0),(257,6),(264,9),(272,2),(288,0),(513,7),(514,6),(516,3),(520,8),(528,4),(544,9),(576,1),(640,2),(768,5),(1025,1),(1026,4),(1028,2),(1032,3),(1040,6),(1056,5),(1088,9),(1152,7),(1280,8),(2049,2),(2050,7),(2052,9),(2056,5),(2064,10),(2080,4),(2112,6),(2176,1),(2304,3)]
theorem ready1 : Ready s7_1 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨2872854048302935172396980344897607817969131033620885976669585249929611228526694682518225482166567057422695973208969956434964185856,10⟩
def b2 : List Entry := [(11,1),(84,4),(3584,0),(161,2),(262,0),(56,0),(448,1),(5,3),(12,5),(17,5),(18,8),(34,5),(36,7),(65,0),(66,2),(72,9),(96,6),(130,3),(132,6),(136,4),(144,7),(257,9),(264,3),(272,6),(288,8),(513,7),(514,4),(516,8),(520,6),(528,2),(544,1),(576,3),(640,9),(768,5),(1025,4),(1026,6),(1028,1),(1032,8),(1040,3),(1056,9),(1088,7),(1152,5),(1280,2),(2049,6),(2050,7),(2052,9),(2056,2),(2064,1),(2080,3),(2112,5),(2176,8),(2304,4)]
theorem ready2 : Ready s7_1 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s7_1 ban w := by
  intro w hw
  simp only [books,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact ready0
  · exact ready1
  · exact ready2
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
theorem colour : Solves s7_1 := by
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
end EFL13M33Three.Seven.Case1

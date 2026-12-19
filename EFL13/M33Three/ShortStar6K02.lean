module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K2
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 40579675092459054165090780758046
theorem blocked : conflict s6_2 ban = true := by decide +kernel
theorem sizes : (table s6_2).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨329510287686269583371718379827723617915788311135137154701143194160859115059447551117071085416997873810553152540310345081487263428625601757816582791048889106432,11⟩
def b0 : List Entry := [(7,0),(25,1),(42,2),(84,2),(224,1),(896,0),(12,7),(18,3),(33,3),(36,10),(48,8),(65,6),(66,5),(72,0),(129,4),(130,7),(132,6),(136,8),(144,5),(257,10),(258,6),(260,1),(264,3),(272,4),(288,7),(320,8),(513,8),(514,4),(516,3),(520,5),(528,6),(544,9),(576,7),(1025,7),(1026,1),(1028,8),(1032,4),(1040,0),(1056,5),(1088,3),(1152,2),(1280,9),(1536,10),(2049,2),(2050,8),(2052,4),(2056,9),(2064,7),(2080,0),(2112,10),(2176,3),(2304,5),(2560,1),(3072,6)]
theorem ready0 : Ready s6_2 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨329510287686271229606305460527921605582159676335354544727345851390721756444304718302358038123629231265061041379114543419970451161690048257967516621484671893504,11⟩
def b1 : List Entry := [(7,1),(25,0),(42,2),(84,2),(224,1),(896,0),(12,6),(18,3),(33,9),(36,0),(48,4),(65,6),(66,8),(72,10),(129,5),(130,4),(132,8),(136,7),(144,6),(257,10),(258,5),(260,3),(264,1),(272,8),(288,6),(320,9),(513,8),(514,6),(516,5),(520,3),(528,9),(544,7),(576,4),(1025,2),(1026,7),(1028,9),(1032,8),(1040,5),(1056,10),(1088,0),(1152,3),(1280,4),(1536,1),(2049,3),(2050,0),(2052,4),(2056,9),(2064,1),(2080,8),(2112,5),(2176,2),(2304,7),(2560,10),(3072,6)]
theorem ready1 : Ready s6_2 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨1414542311861934976272957569423255636319594297360313642031724582479650796359411575952240744531792995181727533238302993666396217426216820918976512,11⟩
def b2 : List Entry := [(7,1),(25,2),(42,0),(84,0),(224,1),(896,0),(12,7),(18,3),(33,7),(36,3),(48,4),(65,5),(66,8),(72,4),(129,4),(130,7),(132,5),(136,6),(144,8),(257,6),(258,5),(260,4),(264,3),(272,9),(288,8),(320,2),(513,3),(514,6),(516,8),(520,5),(528,1),(544,2),(576,9),(1025,8),(1026,2),(1028,9),(1032,1),(1040,10),(1056,5),(1088,6),(1152,3),(1280,7),(1536,4),(2049,10),(2050,4),(2052,6),(2056,8),(2064,5),(2080,9),(2112,3),(2176,2),(2304,1),(2560,7),(3072,0)]
theorem ready2 : Ready s6_2 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s6_2 ban w := by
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
theorem colour : Solves s6_2 := by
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
end EFL13M33Three.Seven.Short6K2

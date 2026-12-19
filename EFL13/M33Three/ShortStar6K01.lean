module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K1
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 2723255856369299968157554668291309617182
theorem blocked : conflict s6_1 ban = true := by decide +kernel
theorem sizes : (table s6_1).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨4256481210115160130381583126638900556943265810016094493296549932076583671808786635018444923130115812195077631285598606700081840128,10⟩
def b0 : List Entry := [(7,3),(25,1),(42,2),(52,0),(448,0),(3584,0),(12,6),(18,6),(33,4),(65,2),(66,8),(68,5),(72,9),(80,4),(96,7),(129,8),(130,5),(132,7),(136,4),(144,9),(160,6),(257,7),(258,1),(260,8),(264,3),(272,5),(288,9),(513,5),(514,7),(516,9),(520,8),(528,3),(544,1),(576,6),(640,2),(768,4),(1025,6),(1026,9),(1028,4),(1032,5),(1040,7),(1056,8),(1088,1),(1152,3),(1280,2),(2049,9),(2050,4),(2052,2),(2056,7),(2064,8),(2080,5),(2112,3),(2176,1),(2304,6)]
theorem ready0 : Ready s6_1 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨2168855883780061500581470186896642593619141682243687708613593897411725759180124697206390453623754594994194686936746498583164878848,10⟩
def b1 : List Entry := [(7,2),(25,1),(42,0),(52,3),(448,0),(3584,0),(12,4),(18,9),(33,4),(65,3),(66,6),(68,1),(72,7),(80,8),(96,5),(129,8),(130,7),(132,6),(136,5),(144,2),(160,9),(257,5),(258,4),(260,9),(264,8),(272,6),(288,7),(513,9),(514,8),(516,7),(520,6),(528,5),(544,2),(576,4),(640,3),(768,1),(1025,7),(1026,5),(1028,8),(1032,3),(1040,4),(1056,6),(1088,9),(1152,1),(1280,2),(2049,6),(2050,1),(2052,5),(2056,9),(2064,7),(2080,8),(2112,2),(2176,4),(2304,3)]
theorem ready1 : Ready s6_1 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1]
theorem ready : ∀ w ∈ books, Ready s6_1 ban w := by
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
theorem colour : Solves s6_1 := by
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
end EFL13M33Three.Seven.Short6K1

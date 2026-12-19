module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case14
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 4953576202823676584455111238
theorem blocked : conflict s7_14 ban = true := by decide +kernel
theorem sizes : (table s7_14).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨54918381281046304456497343001383698315293489869849719427369885308384970943425817500031927733203924539404297008327230669195220195599955874538003529690947018752,10⟩
def b0 : List Entry := [(69,1),(146,3),(296,1),(515,0),(1036,0),(2096,0),(448,0),(6,8),(9,6),(10,7),(17,8),(20,2),(24,5),(33,7),(34,5),(36,4),(66,2),(72,4),(80,7),(96,3),(129,4),(132,5),(136,9),(160,2),(257,5),(258,6),(260,7),(272,9),(516,9),(520,3),(528,4),(544,8),(576,6),(640,1),(768,2),(1025,2),(1026,4),(1040,6),(1056,9),(1088,8),(1152,7),(1280,3),(1536,5),(2049,3),(2050,9),(2052,6),(2056,2),(2112,5),(2176,8),(2304,4),(2560,7),(3072,1)]
theorem ready0 : Ready s7_14 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨274591906405224656874542074748744438716464086734527238455419331266981104662338643652270285689649304792829305373726973768142821851724593887740539205761280458752,11⟩
def b1 : List Entry := [(69,1),(146,1),(296,2),(515,0),(1036,0),(2096,0),(448,0),(6,9),(9,4),(10,10),(17,7),(20,4),(24,6),(33,6),(34,5),(36,8),(66,6),(72,7),(80,5),(96,3),(129,8),(132,2),(136,3),(160,4),(257,5),(258,3),(260,6),(272,8),(516,7),(520,8),(528,3),(544,9),(576,2),(640,5),(768,4),(1025,3),(1026,8),(1040,2),(1056,7),(1088,4),(1152,9),(1280,1),(1536,6),(2049,2),(2050,4),(2052,3),(2056,9),(2112,8),(2176,6),(2304,7),(2560,1),(3072,5)]
theorem ready1 : Ready s7_14 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨54918381281046097152882673582250300405093950104686813428913437839362996518763382252596276830650687838566068235986397811198155984934389885793768676126433353728,10⟩
def b2 : List Entry := [(69,1),(146,1),(296,3),(515,0),(1036,0),(2096,0),(448,0),(6,3),(9,2),(10,8),(17,6),(20,8),(24,7),(33,4),(34,7),(36,2),(66,6),(72,5),(80,4),(96,9),(129,8),(132,4),(136,6),(160,5),(257,9),(258,4),(260,5),(272,2),(516,7),(520,9),(528,5),(544,1),(576,3),(640,2),(768,8),(1025,3),(1026,5),(1040,9),(1056,8),(1088,2),(1152,7),(1280,6),(1536,4),(2049,5),(2050,2),(2052,9),(2056,4),(2112,8),(2176,3),(2304,7),(2560,6),(3072,1)]
theorem ready2 : Ready s7_14 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s7_14 ban w := by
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
theorem colour : Solves s7_14 := by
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
end EFL13M33Three.Seven.Case14

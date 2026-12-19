module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case2
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 40569772782030028603767918969954
theorem blocked : conflict s7_2 ban = true := by decide +kernel
theorem sizes : (table s7_2).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨54918381281045304521414819912932661185025934674806268856057600612378073242641272484685789762468616686032602370844601890416899962314727141638293701277302149376,10⟩
def b0 : List Entry := [(67,2),(140,2),(784,0),(1057,0),(2054,0),(56,1),(448,1),(5,1),(9,5),(10,3),(17,4),(18,7),(20,6),(34,4),(36,7),(68,3),(72,0),(80,8),(96,6),(129,8),(130,9),(144,5),(160,3),(257,3),(258,6),(260,5),(264,7),(288,2),(513,6),(514,1),(516,9),(520,8),(544,5),(576,4),(640,7),(1026,5),(1028,8),(1032,9),(1040,2),(1088,7),(1152,6),(1280,4),(1536,3),(2049,7),(2056,6),(2064,3),(2080,9),(2112,5),(2176,4),(2304,8),(2560,2),(3072,1)]
theorem ready0 : Ready s7_2 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨219673525124179523073751100244831999805371189641305671074146964464495573335830909540203963291266647033591404957495281054965175809542939202497974417388787241728,11⟩
def b1 : List Entry := [(67,2),(140,0),(784,2),(1057,0),(2054,1),(56,1),(448,1),(5,3),(9,9),(10,8),(17,4),(18,7),(20,6),(34,4),(36,2),(68,4),(72,6),(80,0),(96,3),(129,7),(130,3),(144,5),(160,8),(257,8),(258,0),(260,9),(264,4),(288,5),(513,5),(514,6),(516,7),(520,3),(544,9),(576,8),(640,4),(1026,5),(1028,8),(1032,2),(1040,3),(1088,9),(1152,6),(1280,7),(1536,1),(2049,6),(2056,5),(2064,8),(2080,7),(2112,10),(2176,2),(2304,3),(2560,0),(3072,4)]
theorem ready1 : Ready s7_2 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨329510287686269485817076182454309399123964642927882275232134353794779860704770320260787732970404232439606381776225699644134605894536701761059495086627502649600,12⟩
def b2 : List Entry := [(67,2),(140,2),(784,0),(1057,0),(2054,3),(56,1),(448,1),(5,1),(9,7),(10,0),(17,3),(18,6),(20,11),(34,4),(36,5),(68,0),(72,6),(80,7),(96,8),(129,10),(130,8),(144,4),(160,7),(257,9),(258,5),(260,4),(264,3),(288,6),(513,8),(514,9),(516,7),(520,5),(544,3),(576,4),(640,6),(1026,1),(1028,9),(1032,4),(1040,10),(1088,3),(1152,5),(1280,8),(1536,2),(2049,4),(2056,9),(2064,8),(2080,2),(2112,5),(2176,0),(2304,7),(2560,1),(3072,6)]
theorem ready2 : Ready s7_2 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w3 : Ink := ⟨54918381281046511760112012426376527102521760912386302677786866034614738693329834055813645473100475696792172896102670989625823801207043129859720949747788838400,11⟩
def b3 : List Entry := [(67,1),(140,3),(784,0),(1057,0),(2054,0),(56,1),(448,2),(5,6),(9,7),(10,8),(17,8),(18,4),(20,10),(34,7),(36,2),(68,5),(72,0),(80,6),(96,8),(129,9),(130,5),(144,7),(160,6),(257,3),(258,6),(260,1),(264,4),(288,5),(513,5),(514,3),(516,9),(520,2),(544,4),(576,7),(640,1),(1026,2),(1028,4),(1032,5),(1040,9),(1088,3),(1152,8),(1280,7),(1536,6),(2049,2),(2056,6),(2064,5),(2080,3),(2112,10),(2176,4),(2304,9),(2560,8),(3072,1)]
theorem ready3 : Ready s7_2 ban w3 :=
  prepare b3 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2,w3]
theorem ready : ∀ w ∈ books, Ready s7_2 ban w := by
  intro w hw
  simp only [books,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact ready0
  · exact ready1
  · exact ready2
  · exact ready3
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
theorem colour : Solves s7_2 := by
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
end EFL13M33Three.Seven.Case2

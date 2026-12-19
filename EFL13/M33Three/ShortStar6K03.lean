module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K3
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 332428693404455562537249346066497566
theorem blocked : conflict s6_3 ban = true := by decide +kernel
theorem sizes : (table s6_3).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨54918381281045463047708390642580864634696476754857133325425870583509742808571464091435259576325319018208270137559986788060450630210839972436299202916446633984,11⟩
def b0 : List Entry := [(7,2),(25,1),(42,0),(84,0),(224,1),(1792,0),(12,6),(18,4),(33,6),(36,4),(48,10),(65,3),(66,8),(72,5),(129,7),(130,6),(132,3),(136,2),(144,8),(257,8),(258,1),(260,7),(264,9),(272,6),(288,3),(320,4),(384,5),(513,4),(514,7),(516,1),(520,10),(528,5),(544,8),(576,2),(640,9),(1025,9),(1026,3),(1028,5),(1032,8),(1040,2),(1056,7),(1088,10),(1152,4),(2049,5),(2050,10),(2052,8),(2056,4),(2064,7),(2080,9),(2112,6),(2176,0),(2304,2),(2560,3),(3072,1)]
theorem ready0 : Ready s6_3 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨164755143843135023378134408677675527337650375414637435340172766796824477132680190384459627010673342538429241699105710892564922462338628899707779845134715191296,11⟩
def b1 : List Entry := [(7,1),(25,2),(42,0),(84,0),(224,1),(1792,0),(12,7),(18,8),(33,9),(36,2),(48,7),(65,3),(66,2),(72,4),(129,8),(130,3),(132,6),(136,9),(144,5),(257,5),(258,10),(260,9),(264,3),(272,4),(288,8),(320,6),(384,7),(513,6),(514,9),(516,5),(520,8),(528,1),(544,3),(576,7),(640,4),(1025,4),(1026,7),(1028,8),(1032,1),(1040,6),(1056,10),(1088,5),(1152,2),(2049,7),(2050,6),(2052,10),(2056,5),(2064,9),(2080,4),(2112,8),(2176,0),(2304,1),(2560,2),(3072,3)]
theorem ready1 : Ready s6_3 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨109836762562089950548994807536896255096728438535122260795794518530840063694003989487454221689493308128036672414362463920927423540402644340949589098173326950400,11⟩
def b2 : List Entry := [(7,2),(25,1),(42,0),(84,0),(224,1),(1792,0),(12,9),(18,9),(33,3),(36,6),(48,5),(65,5),(66,6),(72,3),(129,6),(130,7),(132,4),(136,8),(144,2),(257,4),(258,1),(260,7),(264,5),(272,8),(288,10),(320,2),(384,9),(513,7),(514,3),(516,8),(520,2),(528,10),(544,9),(576,4),(640,5),(1025,8),(1026,5),(1028,1),(1032,7),(1040,6),(1056,4),(1088,9),(1152,3),(2049,9),(2050,10),(2052,5),(2056,6),(2064,4),(2080,7),(2112,8),(2176,0),(2304,3),(2560,1),(3072,2)]
theorem ready2 : Ready s6_3 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s6_3 ban w := by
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
theorem colour : Solves s6_3 := by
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
end EFL13M33Three.Seven.Short6K3

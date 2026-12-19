module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short5K5
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 40564819811766466831292959997982
theorem blocked : conflict s5_5 ban = true := by decide +kernel
theorem sizes : (table s5_5).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨1475513963235296798919967628592064857833590128555635929838169620943066701136892668791137894958742937418984104023629732181843768060513325617774592,11⟩
def b0 : List Entry := [(7,2),(25,1),(42,0),(196,0),(784,0),(12,3),(18,7),(20,8),(33,8),(36,5),(48,6),(65,7),(66,9),(72,10),(80,4),(96,3),(129,4),(130,3),(136,2),(144,5),(160,9),(257,6),(258,4),(260,9),(264,7),(288,1),(320,2),(384,8),(513,3),(514,8),(516,6),(520,4),(544,10),(576,5),(640,1),(1025,5),(1026,10),(1028,1),(1032,8),(1040,2),(1056,4),(1088,6),(1152,7),(1280,3),(1536,9),(2049,10),(2050,1),(2052,4),(2056,9),(2064,3),(2080,2),(2112,8),(2176,6),(2304,5),(2560,7),(3072,0)]
theorem ready0 : Ready s5_5 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨1438930972411278665580626297783863361141093973655693664690914726906694029188788488581271177213737804518084959872752729528568204757813587744915456,11⟩
def b1 : List Entry := [(7,1),(25,2),(42,0),(196,0),(784,0),(12,7),(18,3),(20,8),(33,3),(36,6),(48,7),(65,6),(66,7),(72,10),(80,5),(96,4),(129,7),(130,6),(136,4),(144,9),(160,1),(257,9),(258,10),(260,4),(264,8),(288,5),(320,3),(384,2),(513,4),(514,2),(516,5),(520,3),(544,9),(576,1),(640,8),(1025,10),(1026,9),(1028,3),(1032,1),(1040,4),(1056,2),(1088,8),(1152,5),(1280,7),(1536,6),(2049,5),(2050,4),(2052,2),(2056,6),(2064,10),(2080,8),(2112,9),(2176,3),(2304,1),(2560,7),(3072,0)]
theorem ready1 : Ready s5_5 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨1841343871475455820986936058153074975163577531105580324277310883040062641599625179687937265078057414411383499855458849908414217806562411450204160,11⟩
def b2 : List Entry := [(7,2),(25,1),(42,0),(196,0),(784,0),(12,10),(18,8),(20,7),(33,3),(36,8),(48,4),(65,6),(66,9),(72,3),(80,5),(96,7),(129,4),(130,3),(136,8),(144,6),(160,9),(257,5),(258,6),(260,9),(264,4),(288,2),(320,1),(384,7),(513,8),(514,10),(516,6),(520,5),(544,1),(576,4),(640,2),(1025,10),(1026,1),(1028,4),(1032,9),(1040,3),(1056,6),(1088,2),(1152,5),(1280,8),(1536,7),(2049,7),(2050,4),(2052,3),(2056,6),(2064,2),(2080,5),(2112,8),(2176,1),(2304,10),(2560,9),(3072,0)]
theorem ready2 : Ready s5_5 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s5_5 ban w := by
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
theorem colour : Solves s5_5 := by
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
end EFL13M33Three.Seven.Short5K5

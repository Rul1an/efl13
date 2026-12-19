module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K16
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 121694464271002246600227838672926
theorem blocked : conflict s6_16 ban = true := by decide +kernel
theorem sizes : (table s6_16).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨164755143843135998924556382427327336357375316594733545552905311839773280555664925069647343234764534068503535210866642699364882402589583779914493300252355854336,11⟩
def b0 : List Entry := [(7,2),(25,1),(42,0),(196,0),(784,2),(1344,1),(12,5),(18,7),(20,8),(33,3),(36,1),(48,5),(65,8),(66,3),(72,2),(80,4),(96,9),(129,4),(130,9),(136,6),(144,3),(160,7),(257,7),(258,8),(260,10),(264,3),(288,6),(384,5),(513,5),(514,6),(516,3),(520,4),(544,8),(576,10),(640,1),(1025,6),(1026,5),(1028,7),(1032,8),(1040,9),(1056,4),(1152,2),(1536,0),(2049,0),(2050,1),(2052,9),(2056,10),(2064,6),(2080,2),(2112,5),(2176,8),(2304,4),(2560,7),(3072,3)]
theorem ready0 : Ready s6_16 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨1597457265982013035987148767854265791677431207928215373515997966175279317345417368319145123085394254914080785006866122068792359280285721305284608,11⟩
def b1 : List Entry := [(7,1),(25,2),(42,0),(196,0),(784,0),(1344,1),(12,3),(18,3),(20,10),(33,4),(36,8),(48,5),(65,6),(66,5),(72,4),(80,8),(96,7),(129,3),(130,2),(136,1),(144,6),(160,9),(257,7),(258,8),(260,5),(264,6),(288,3),(384,4),(513,5),(514,4),(516,2),(520,9),(544,6),(576,10),(640,7),(1025,9),(1026,10),(1028,4),(1032,5),(1040,7),(1056,2),(1152,8),(1536,3),(2049,10),(2050,6),(2052,9),(2056,7),(2064,4),(2080,1),(2112,3),(2176,5),(2304,2),(2560,8),(3072,0)]
theorem ready1 : Ready s6_16 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨219673525124181266862980378318314237371654304872272779846864231972697311342388299291707333043708382953200561501099580863095883416421755873003327447580384690176,11⟩
def b2 : List Entry := [(7,2),(25,1),(42,0),(196,0),(784,2),(1344,1),(12,5),(18,8),(20,3),(33,3),(36,9),(48,5),(65,8),(66,3),(72,2),(80,6),(96,4),(129,6),(130,1),(136,9),(144,4),(160,7),(257,7),(258,9),(260,6),(264,4),(288,8),(384,5),(513,4),(514,6),(516,7),(520,3),(544,1),(576,5),(640,8),(1025,5),(1026,7),(1028,8),(1032,6),(1040,9),(1056,2),(1152,3),(1536,0),(2049,0),(2050,5),(2052,1),(2056,8),(2064,7),(2080,6),(2112,10),(2176,2),(2304,3),(2560,9),(3072,4)]
theorem ready2 : Ready s6_16 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s6_16 ban w := by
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
theorem colour : Solves s6_16 := by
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
end EFL13M33Three.Seven.Short6K16

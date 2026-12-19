module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K18
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 121719220653936098803685357961246
theorem blocked : conflict s6_18 ban = true := by decide +kernel
theorem sizes : (table s6_18).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨219497944944098749108406796864355773916221729115936101061358255828114429692616840901541576757360832641035231040006988361384258801197027942203392,11⟩
def b0 : List Entry := [(7,0),(25,3),(42,1),(196,2),(832,0),(1408,1),(12,5),(18,2),(20,1),(33,6),(36,9),(48,0),(65,1),(66,6),(72,4),(80,8),(96,7),(129,4),(130,5),(136,0),(144,7),(160,8),(257,5),(258,4),(260,3),(264,10),(272,9),(288,2),(513,7),(514,9),(516,8),(520,6),(528,4),(544,5),(640,3),(1025,8),(1026,3),(1028,7),(1032,9),(1040,6),(1056,4),(1088,5),(1536,2),(2049,2),(2050,10),(2052,4),(2056,7),(2064,5),(2080,3),(2112,9),(2176,6),(2304,8),(2560,1),(3072,0)]
theorem ready0 : Ready s6_18 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨329510287686271119857332988477680592099348498984375479730410834269655907938702237059515350577829057445012957788093327599841516178716939696086480829653355331584,11⟩
def b1 : List Entry := [(7,3),(25,0),(42,1),(196,2),(832,1),(1408,0),(12,6),(18,2),(20,8),(33,5),(36,0),(48,3),(65,7),(66,6),(72,8),(80,5),(96,4),(129,1),(130,5),(136,4),(144,9),(160,6),(257,4),(258,8),(260,7),(264,9),(272,6),(288,10),(513,6),(514,0),(516,5),(520,3),(528,4),(544,2),(640,7),(1025,2),(1026,4),(1028,1),(1032,10),(1040,7),(1056,9),(1088,3),(1536,8),(2049,10),(2050,7),(2052,4),(2056,5),(2064,1),(2080,8),(2112,0),(2176,3),(2304,2),(2560,9),(3072,6)]
theorem ready1 : Ready s6_18 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨219673525124180510814503348663252532217545007649441568822346286275757874484039724630763131336485462153863670338231102602308220346232030713050786370282560946176,11⟩
def b2 : List Entry := [(7,3),(25,0),(42,1),(196,2),(832,1),(1408,0),(12,5),(18,2),(20,1),(33,2),(36,9),(48,3),(65,5),(66,0),(72,7),(80,4),(96,8),(129,6),(130,7),(136,8),(144,5),(160,4),(257,8),(258,5),(260,10),(264,4),(272,7),(288,6),(513,4),(514,10),(516,0),(520,9),(528,6),(544,7),(640,3),(1025,1),(1026,8),(1028,7),(1032,3),(1040,9),(1056,5),(1088,6),(1536,2),(2049,7),(2050,9),(2052,6),(2056,10),(2064,8),(2080,0),(2112,3),(2176,1),(2304,2),(2560,5),(3072,4)]
theorem ready2 : Ready s6_18 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s6_18 ban w := by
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
theorem colour : Solves s6_18 := by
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
end EFL13M33Three.Seven.Short6K18

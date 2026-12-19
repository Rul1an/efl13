module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K11
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 332306998948044127932880079252799518
theorem blocked : conflict s6_11 ban = true := by decide +kernel
theorem sizes : (table s6_11).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨219673525124180096207274009824955951859416137163526256937928459953179619164518074128131959453711499444199248195097142892307400863280440980994638879034951335936,11⟩
def b0 : List Entry := [(7,0),(25,2),(42,1),(196,1),(336,0),(1568,0),(12,10),(18,6),(20,3),(33,8),(36,6),(48,5),(65,3),(66,4),(72,6),(96,7),(129,5),(130,8),(136,9),(144,4),(160,3),(257,9),(258,2),(260,5),(264,3),(288,4),(384,7),(513,10),(514,5),(516,4),(520,7),(528,8),(576,2),(640,6),(768,1),(1025,1),(1026,3),(1028,9),(1032,8),(1040,7),(1088,5),(1152,2),(1280,6),(2049,6),(2050,9),(2052,7),(2056,5),(2064,1),(2080,2),(2112,10),(2176,0),(2304,8),(2560,3),(3072,4)]
theorem ready0 : Ready s6_11 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨494265431529405070134403226036546572835565442185623703452449495194756146059215513585794134997922091382572879886302233667274201085848483103448464656626279776256,11⟩
def b1 : List Entry := [(7,0),(25,2),(42,1),(196,1),(336,0),(1568,0),(12,3),(18,5),(20,4),(33,5),(36,8),(48,7),(65,4),(66,8),(72,10),(96,6),(129,6),(130,7),(136,9),(144,3),(160,4),(257,7),(258,9),(260,2),(264,6),(288,3),(384,5),(513,1),(514,3),(516,5),(520,7),(528,8),(576,9),(640,2),(768,4),(1025,10),(1026,2),(1028,7),(1032,4),(1040,6),(1088,3),(1152,8),(1280,1),(2049,3),(2050,4),(2052,10),(2056,5),(2064,1),(2080,2),(2112,7),(2176,0),(2304,8),(2560,6),(3072,9)]
theorem ready1 : Ready s6_11 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨384428668967316095131830392243967986819677176016423598800067182903764530397773981913860734108154511374146998921463299106359030383102950675076181568797762650112,11⟩
def b2 : List Entry := [(7,2),(25,0),(42,1),(196,0),(336,1),(1568,0),(12,5),(18,10),(20,3),(33,8),(36,6),(48,7),(65,4),(66,6),(72,7),(96,5),(129,6),(130,3),(136,2),(144,8),(160,4),(257,5),(258,9),(260,4),(264,8),(288,3),(384,7),(513,1),(514,8),(516,7),(520,3),(528,4),(576,9),(640,5),(768,2),(1025,9),(1026,5),(1028,8),(1032,4),(1040,2),(1088,3),(1152,1),(1280,6),(2049,3),(2050,4),(2052,1),(2056,6),(2064,5),(2080,2),(2112,8),(2176,9),(2304,0),(2560,10),(3072,7)]
theorem ready2 : Ready s6_11 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w3 : Ink := ⟨219673525124181071753695983566985626905556996163442759967049021642400014869444545052401504213182469408857858413078069679894395637066146342939325494328452710400,11⟩
def b3 : List Entry := [(7,2),(25,0),(42,1),(196,0),(336,1),(1568,0),(12,5),(18,10),(20,4),(33,6),(36,7),(48,5),(65,7),(66,6),(72,2),(96,8),(129,4),(130,8),(136,6),(144,2),(160,3),(257,5),(258,9),(260,3),(264,8),(288,4),(384,7),(513,9),(514,5),(516,6),(520,3),(528,7),(576,4),(640,1),(768,2),(1025,1),(1026,3),(1028,8),(1032,7),(1040,9),(1088,5),(1152,10),(1280,6),(2049,3),(2050,7),(2052,1),(2056,10),(2064,6),(2080,2),(2112,9),(2176,5),(2304,0),(2560,8),(3072,4)]
theorem ready3 : Ready s6_11 ban w3 :=
  prepare b3 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2,w3]
theorem ready : ∀ w ∈ books, Ready s6_11 ban w := by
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
theorem colour : Solves s6_11 := by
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
end EFL13M33Three.Seven.Short6K11

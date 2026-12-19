module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case0
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 2723255856369299968452738606669754875982
theorem blocked : conflict s7_0 ban = true := by decide +kernel
theorem sizes : (table s7_0).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨4551618902165137876789168066221472954729255733446958890103305477790340772650244487240133233803940869497476961782714143695928819712,11⟩
def b0 : List Entry := [(73,1),(146,2),(292,4),(3584,0),(7,0),(56,0),(448,0),(10,6),(12,7),(17,4),(20,6),(33,8),(34,10),(66,5),(68,8),(80,9),(96,2),(129,7),(132,5),(136,3),(160,1),(257,3),(258,8),(264,2),(272,5),(513,2),(514,9),(516,3),(520,5),(528,8),(544,7),(576,4),(640,6),(768,1),(1025,5),(1026,7),(1028,2),(1032,4),(1040,1),(1056,6),(1088,3),(1152,8),(1280,9),(2049,9),(2050,3),(2052,1),(2056,8),(2064,10),(2080,5),(2112,7),(2176,4),(2304,6)]
theorem ready0 : Ready s7_0 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨6509275336588322367322761774992888615229174393149312642936183653573521111309609739924244936237156295588214184469796214220688392192,11⟩
def b1 : List Entry := [(73,0),(146,0),(292,0),(3584,0),(7,1),(56,4),(448,2),(10,8),(12,6),(17,3),(20,2),(33,7),(34,6),(66,7),(68,3),(80,1),(96,5),(129,6),(132,5),(136,9),(160,8),(257,8),(258,3),(264,1),(272,5),(513,5),(514,2),(516,8),(520,7),(528,6),(544,1),(576,9),(640,3),(768,4),(1025,9),(1026,5),(1028,10),(1032,3),(1040,7),(1056,2),(1088,8),(1152,4),(1280,6),(2049,2),(2050,4),(2052,7),(2056,5),(2064,8),(2080,3),(2112,6),(2176,1),(2304,9)]
theorem ready1 : Ready s7_0 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨977474374587518988453747888088959961532088008595033961831552396147708815803026409575134243041837345282380277291551016800357974016,10⟩
def b2 : List Entry := [(73,0),(146,0),(292,0),(3584,0),(7,1),(56,1),(448,3),(10,8),(12,7),(17,8),(20,2),(33,6),(34,3),(66,2),(68,4),(80,6),(96,5),(129,4),(132,5),(136,6),(160,7),(257,2),(258,4),(264,5),(272,7),(513,7),(514,5),(516,6),(520,3),(528,4),(544,2),(576,1),(640,8),(768,9),(1025,9),(1026,7),(1028,3),(1032,2),(1040,5),(1056,4),(1088,8),(1152,1),(1280,6),(2049,5),(2050,6),(2052,9),(2056,4),(2064,3),(2080,8),(2112,7),(2176,2),(2304,1)]
theorem ready2 : Ready s7_0 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w3 : Ink := ⟨3051561274681816529495896330655965153978598207109315256450202039358961808130914916062225191752013385620100500502793111959375314944,11⟩
def b3 : List Entry := [(73,3),(146,4),(292,1),(3584,0),(7,0),(56,0),(448,0),(10,1),(12,8),(17,6),(20,7),(33,4),(34,2),(66,7),(68,10),(80,5),(96,6),(129,1),(132,6),(136,2),(160,7),(257,2),(258,3),(264,5),(272,8),(513,8),(514,9),(516,4),(520,6),(528,1),(544,5),(576,2),(640,3),(768,7),(1025,7),(1026,8),(1028,5),(1032,4),(1040,2),(1056,3),(1088,9),(1152,10),(1280,6),(2049,5),(2050,6),(2052,2),(2056,7),(2064,3),(2080,9),(2112,1),(2176,8),(2304,4)]
theorem ready3 : Ready s7_0 ban w3 :=
  prepare b3 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w4 : Ink := ⟨3747436383460181928173768638124841873958696412140989084153673920872114243379527310460021878395564048017741439265058330633355722752,11⟩
def b4 : List Entry := [(73,0),(146,0),(292,0),(3584,0),(7,1),(56,2),(448,1),(10,5),(12,6),(17,5),(20,7),(33,9),(34,6),(66,8),(68,4),(80,3),(96,5),(129,6),(132,10),(136,8),(160,4),(257,2),(258,7),(264,3),(272,4),(513,3),(514,2),(516,5),(520,4),(528,1),(544,7),(576,6),(640,9),(768,8),(1025,4),(1026,9),(1028,3),(1032,7),(1040,8),(1056,1),(1088,2),(1152,5),(1280,6),(2049,8),(2050,4),(2052,2),(2056,1),(2064,6),(2080,3),(2112,9),(2176,7),(2304,5)]
theorem ready4 : Ready s7_0 ban w4 :=
  prepare b4 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2,w3,w4]
theorem ready : ∀ w ∈ books, Ready s7_0 ban w := by
  intro w hw
  simp only [books,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl
  · exact ready0
  · exact ready1
  · exact ready2
  · exact ready3
  · exact ready4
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
theorem colour : Solves s7_0 := by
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
end EFL13M33Three.Seven.Case0

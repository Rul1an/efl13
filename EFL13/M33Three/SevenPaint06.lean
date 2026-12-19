module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case6
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 2722258935372461281843208656562488429640
theorem blocked : conflict s7_6 ban = true := by decide +kernel
theorem sizes : (table s7_6).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨1377959321037922093135312430293676872492679300681895914358275139772976602763002854856680928049704513012942671350556965748950001529044307704744288,10⟩
def b0 : List Entry := [(73,1),(146,2),(548,2),(3073,0),(262,1),(56,0),(448,0),(3,6),(5,9),(10,5),(12,7),(17,3),(20,4),(33,5),(34,3),(66,8),(68,5),(80,6),(96,4),(129,7),(132,3),(136,4),(160,1),(257,2),(264,8),(272,7),(288,6),(513,4),(514,0),(520,6),(528,8),(576,9),(640,5),(768,3),(1026,7),(1028,6),(1032,3),(1040,5),(1056,8),(1088,2),(1152,9),(1280,4),(1536,1),(2050,4),(2052,8),(2056,2),(2064,1),(2080,9),(2112,3),(2176,6),(2304,5),(2560,7)]
theorem ready0 : Ready s7_6 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨597522183458922009941347495528741200759719206947081349620849958834156288414578289371958361126080645940810496670762505132088988589378980579313312,11⟩
def b1 : List Entry := [(73,1),(146,1),(548,2),(3073,0),(262,0),(56,0),(448,4),(3,10),(5,6),(10,4),(12,8),(17,3),(20,5),(33,7),(34,3),(66,9),(68,7),(80,2),(96,5),(129,2),(132,3),(136,7),(160,6),(257,9),(264,3),(272,6),(288,8),(513,8),(514,5),(520,9),(528,4),(576,6),(640,0),(768,7),(1026,6),(1028,9),(1032,2),(1040,7),(1056,4),(1088,3),(1152,8),(1280,5),(1536,1),(2050,7),(2052,4),(2056,6),(2064,9),(2080,1),(2112,8),(2176,5),(2304,2),(2560,3)]
theorem ready1 : Ready s7_6 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨280469596317458855082969519505827033394970322215225635988713430889414711477254196317882359552876483174786899408587764493654848727014632612956496,10⟩
def b2 : List Entry := [(73,1),(146,2),(548,2),(3073,0),(262,1),(56,0),(448,0),(3,5),(5,9),(10,6),(12,7),(17,8),(20,4),(33,6),(34,3),(66,8),(68,5),(80,7),(96,4),(129,4),(132,3),(136,9),(160,1),(257,2),(264,5),(272,3),(288,7),(513,3),(514,0),(520,4),(528,5),(576,9),(640,8),(768,6),(1026,9),(1028,6),(1032,2),(1040,1),(1056,8),(1088,3),(1152,5),(1280,4),(1536,7),(2050,4),(2052,8),(2056,3),(2064,6),(2080,5),(2112,2),(2176,7),(2304,9),(2560,1)]
theorem ready2 : Ready s7_6 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s7_6 ban w := by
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
theorem colour : Solves s7_6 := by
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
end EFL13M33Three.Seven.Case6

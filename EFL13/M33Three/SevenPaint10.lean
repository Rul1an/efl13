module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case10
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 332307003899804875325179966172776552
theorem blocked : conflict s7_10 ban = true := by decide +kernel
theorem sizes : (table s7_10).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨109836762562090926095416781286225849571921760029153746867420036381845913371019262385834133834658503840026767422756521948485938259247080277153428286048819151488,10⟩
def b0 : List Entry := [(73,1),(146,0),(1540,0),(2081,0),(262,1),(56,2),(448,2),(3,8),(5,2),(10,7),(12,6),(17,3),(20,5),(34,6),(36,8),(66,5),(68,7),(80,9),(96,4),(129,4),(132,3),(136,8),(160,5),(257,6),(264,0),(272,7),(288,3),(513,5),(514,2),(520,4),(528,8),(544,7),(576,3),(640,1),(768,9),(1025,7),(1026,3),(1032,5),(1040,4),(1056,1),(1088,6),(1152,9),(1280,8),(2050,4),(2052,9),(2056,3),(2064,1),(2112,8),(2176,7),(2304,5),(2560,6),(3072,2)]
theorem ready0 : Ready s7_10 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨439347050248359216868126045892981836752040226828067230333020338679507843528813222018155582825092838634887974453111504566636580486873267385924323586931356272256,10⟩
def b1 : List Entry := [(73,2),(146,2),(1540,0),(2081,0),(262,1),(56,1),(448,0),(3,8),(5,6),(10,0),(12,4),(17,3),(20,5),(34,6),(36,7),(66,4),(68,8),(80,7),(96,3),(129,1),(132,3),(136,8),(160,4),(257,5),(264,6),(272,8),(288,9),(513,4),(514,3),(520,7),(528,9),(544,8),(576,5),(640,6),(768,2),(1025,7),(1026,5),(1032,3),(1040,6),(1056,2),(1088,1),(1152,9),(1280,4),(2050,7),(2052,2),(2056,9),(2064,4),(2112,6),(2176,5),(2304,3),(2560,1),(3072,8)]
theorem ready1 : Ready s7_10 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1]
theorem ready : ∀ w ∈ books, Ready s7_10 ban w := by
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
theorem colour : Solves s7_10 := by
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
end EFL13M33Three.Seven.Case10

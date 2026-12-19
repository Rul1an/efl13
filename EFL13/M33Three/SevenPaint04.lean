module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case4
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 332307003899802809289843719837140552
theorem blocked : conflict s7_4 ban = true := by decide +kernel
theorem sizes : (table s7_4).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨439347050248360192414548019640007191081045229696049176729867049864699108971331146498009856966091402443304601389332267433979361676362878633694031214314500129344,10⟩
def b0 : List Entry := [(73,1),(146,2),(292,1),(1537,0),(2054,0),(56,0),(448,0),(3,4),(5,2),(10,9),(12,8),(17,8),(20,7),(33,6),(34,3),(66,7),(68,5),(80,6),(96,8),(129,7),(132,4),(136,6),(160,5),(257,5),(258,6),(264,4),(272,3),(514,1),(516,3),(520,7),(528,5),(544,4),(576,2),(640,9),(768,8),(1026,5),(1028,6),(1032,2),(1040,4),(1056,9),(1088,3),(1152,1),(1280,7),(2049,9),(2056,5),(2064,1),(2080,7),(2112,4),(2176,3),(2304,2),(2560,6),(3072,8)]
theorem ready0 : Ready s7_4 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨384428668967315314694692813252145940546893379664087703688432223853006386990141151056617549887543971856311107548964497735439229759006418486226336255879920616592,10⟩
def b1 : List Entry := [(73,1),(146,1),(292,2),(1537,0),(2054,0),(56,0),(448,0),(3,9),(5,4),(10,7),(12,6),(17,6),(20,8),(33,5),(34,3),(66,6),(68,7),(80,2),(96,4),(129,7),(132,3),(136,8),(160,6),(257,3),(258,4),(264,5),(272,7),(514,2),(516,5),(520,3),(528,9),(544,7),(576,8),(640,4),(768,1),(1026,8),(1028,1),(1032,2),(1040,4),(1056,9),(1088,3),(1152,5),(1280,6),(2049,8),(2056,4),(2064,3),(2080,1),(2112,5),(2176,2),(2304,9),(2560,6),(3072,7)]
theorem ready1 : Ready s7_4 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1]
theorem ready : ∀ w ∈ books, Ready s7_4 ban w := by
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
theorem colour : Solves s7_4 := by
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
end EFL13M33Three.Seven.Case4

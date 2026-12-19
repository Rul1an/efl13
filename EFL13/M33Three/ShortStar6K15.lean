module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K15
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 2722258975932327523015238552899339599902
theorem blocked : conflict s6_15 ban = true := by decide +kernel
theorem sizes : (table s6_15).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨243886605493443391521282879238545554984584792041158133596504967622496867816927651705723817162033993405638569923680204296091947501602818087714816,11⟩
def b0 : List Entry := [(7,3),(25,1),(42,0),(196,2),(784,0),(3104,2),(12,4),(18,2),(20,5),(33,4),(36,6),(48,3),(65,0),(66,8),(72,9),(80,7),(96,5),(129,6),(130,4),(136,10),(144,8),(160,1),(257,8),(258,5),(260,10),(264,2),(288,7),(320,1),(384,3),(513,2),(514,9),(516,7),(520,3),(544,8),(576,6),(640,5),(1025,5),(1026,1),(1028,0),(1032,8),(1040,9),(1088,3),(1152,7),(1280,6),(1536,4),(2049,7),(2050,6),(2052,8),(2056,5),(2064,10),(2112,4),(2176,0),(2304,9),(2560,1)]
theorem ready0 : Ready s6_15 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨1780372220102093695079178204537245392599388676599956621865674683917394339038328364479444262376863130348658554045143609404794572969465868732858368,10⟩
def b1 : List Entry := [(7,0),(25,1),(42,2),(196,2),(784,0),(3104,3),(12,4),(18,3),(20,6),(33,6),(36,5),(48,7),(65,3),(66,8),(72,5),(80,9),(96,0),(129,7),(130,6),(136,8),(144,5),(160,9),(257,2),(258,7),(260,9),(264,3),(288,8),(320,4),(384,1),(513,5),(514,1),(516,8),(520,7),(544,4),(576,6),(640,3),(1025,9),(1026,4),(1028,1),(1032,6),(1040,8),(1088,7),(1152,0),(1280,5),(1536,2),(2049,8),(2050,5),(2052,7),(2056,0),(2064,2),(2112,1),(2176,4),(2304,6),(2560,9)]
theorem ready1 : Ready s6_15 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1]
theorem ready : ∀ w ∈ books, Ready s6_15 ban w := by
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
theorem colour : Solves s6_15 := by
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
end EFL13M33Three.Seven.Short6K15

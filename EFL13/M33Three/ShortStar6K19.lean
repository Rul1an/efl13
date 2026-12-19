module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K19
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 2722258975991752268136404615047673987102
theorem blocked : conflict s6_19 ban = true := by decide +kernel
theorem sizes : (table s6_19).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨280469596317453943341929348434887381026219516327157002109860943091100639902816123545413793545172514046889148650806596511112205028325678820360192,10⟩
def b0 : List Entry := [(7,2),(25,1),(42,0),(196,1),(832,0),(3200,0),(12,4),(18,3),(20,0),(33,3),(36,7),(48,4),(65,8),(66,5),(72,3),(80,9),(96,6),(129,7),(130,6),(136,8),(144,5),(160,2),(257,6),(258,1),(260,8),(264,9),(272,7),(288,5),(384,4),(513,4),(514,9),(516,6),(520,5),(528,2),(544,8),(640,3),(1025,9),(1026,8),(1028,5),(1032,2),(1040,6),(1056,1),(1088,4),(1280,3),(1536,7),(2049,5),(2050,4),(2052,3),(2056,6),(2064,8),(2080,9),(2112,7),(2304,2),(2560,1)]
theorem ready0 : Ready s6_19 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨1816955210926106976246554823901952335284541377008097122043584179306265434133699799042504406795204139254577115357617199793567962476990632982216704,11⟩
def b1 : List Entry := [(7,2),(25,1),(42,0),(196,1),(832,0),(3200,0),(12,10),(18,3),(20,0),(33,4),(36,9),(48,6),(65,3),(66,8),(72,7),(80,9),(96,5),(129,8),(130,7),(136,6),(144,5),(160,3),(257,5),(258,9),(260,6),(264,8),(272,2),(288,7),(384,4),(513,7),(514,10),(516,3),(520,4),(528,8),(544,1),(640,2),(1025,9),(1026,6),(1028,7),(1032,3),(1040,4),(1056,8),(1088,2),(1280,1),(1536,5),(2049,6),(2050,1),(2052,8),(2056,5),(2064,7),(2080,2),(2112,4),(2304,3),(2560,9)]
theorem ready1 : Ready s6_19 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1]
theorem ready : ∀ w ∈ books, Ready s6_19 ban w := by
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
theorem colour : Solves s6_19 := by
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
end EFL13M33Three.Seven.Short6K19

module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short5K4
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 1813388819497238065758238
theorem blocked : conflict s5_4 ban = true := by decide +kernel
theorem sizes : (table s5_4).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨164755143843136303782813249222233346910550077729221941525502447384720839107053380605204484434526401379444416069617670206898251734815161133379851751695867445248,11⟩
def b0 : List Entry := [(7,1),(25,2),(42,0),(196,2),(336,0),(12,3),(18,3),(20,5),(33,3),(36,4),(48,10),(65,8),(66,4),(72,9),(96,5),(129,6),(130,7),(136,8),(144,9),(160,1),(257,7),(258,6),(260,9),(264,5),(288,8),(384,3),(513,5),(514,10),(516,0),(520,7),(528,6),(544,2),(576,3),(640,4),(768,1),(1025,0),(1026,2),(1028,8),(1032,10),(1040,7),(1056,6),(1088,1),(1152,5),(1280,4),(1536,9),(2049,4),(2050,5),(2052,10),(2056,6),(2064,1),(2080,9),(2112,7),(2176,0),(2304,2),(2560,8),(3072,3)]
theorem ready0 : Ready s5_4 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨164755143843136486697767369298527650319945017976122160067588109174508818531281663610835669277677849679938718659956136735507659101074003910830985885567268421632,11⟩
def b1 : List Entry := [(7,1),(25,2),(42,0),(196,0),(336,1),(12,5),(18,6),(20,3),(33,3),(36,4),(48,7),(65,8),(66,3),(72,6),(96,9),(129,7),(130,4),(136,9),(144,5),(160,8),(257,6),(258,9),(260,7),(264,8),(288,2),(384,3),(513,4),(514,7),(516,10),(520,3),(528,0),(544,6),(576,2),(640,1),(768,5),(1025,0),(1026,2),(1028,9),(1032,1),(1040,10),(1056,5),(1088,7),(1152,6),(1280,4),(1536,8),(2049,5),(2050,10),(2052,6),(2056,7),(2064,8),(2080,1),(2112,4),(2176,2),(2304,0),(2560,9),(3072,3)]
theorem ready1 : Ready s5_4 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨494265431529404094587981252287669161796815677440502649329072702758195564345038362165945915404567712172733456062010487570969931455729043391533767868634534772736,11⟩
def b2 : List Entry := [(7,1),(25,2),(42,0),(196,0),(336,1),(12,3),(18,3),(20,6),(33,3),(36,9),(48,7),(65,8),(66,6),(72,7),(96,5),(129,6),(130,8),(136,1),(144,4),(160,2),(257,7),(258,9),(260,10),(264,8),(288,4),(384,5),(513,5),(514,4),(516,7),(520,10),(528,8),(544,6),(576,3),(640,9),(768,2),(1025,4),(1026,10),(1028,8),(1032,6),(1040,5),(1056,1),(1088,2),(1152,7),(1280,3),(1536,0),(2049,0),(2050,7),(2052,2),(2056,5),(2064,10),(2080,8),(2112,4),(2176,3),(2304,6),(2560,1),(3072,9)]
theorem ready2 : Ready s5_4 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s5_4 ban w := by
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
theorem colour : Solves s5_4 := by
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
end EFL13M33Three.Seven.Short5K4

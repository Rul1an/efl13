module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K14
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 2723255856364348208000494211987421708318
theorem blocked : conflict s6_14 ban = true := by decide +kernel
theorem sizes : (table s6_14).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨4207742875648195596426073284458319776361114751549197344364981444882858922597981281520757058356873011274149215094345643958080634880,11⟩
def b0 : List Entry := [(7,2),(25,1),(42,0),(196,4),(336,3),(3584,0),(12,10),(18,6),(20,0),(33,4),(36,6),(48,9),(65,0),(66,5),(72,2),(96,1),(129,7),(130,3),(136,9),(144,5),(160,8),(257,8),(258,9),(260,5),(264,4),(288,7),(384,0),(513,6),(514,8),(516,7),(520,5),(528,4),(544,3),(576,9),(640,1),(768,2),(1025,5),(1026,10),(1028,9),(1032,3),(1040,7),(1056,2),(1088,8),(1152,6),(1280,1),(2049,3),(2050,4),(2052,1),(2056,8),(2064,10),(2080,5),(2112,7),(2176,2),(2304,6)]
theorem ready0 : Ready s6_14 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨2168855883780057078557611933762162321101494705946171520866520505354255601679436472821291033174906231489590143692311444354052915200,10⟩
def b1 : List Entry := [(7,0),(25,2),(42,1),(196,1),(336,0),(3584,0),(12,4),(18,3),(20,7),(33,5),(36,2),(48,9),(65,6),(66,4),(72,3),(96,7),(129,3),(130,8),(136,9),(144,6),(160,0),(257,9),(258,7),(260,8),(264,6),(288,4),(384,5),(513,4),(514,9),(516,3),(520,8),(528,5),(544,6),(576,2),(640,7),(768,1),(1025,7),(1026,6),(1028,9),(1032,5),(1040,1),(1056,3),(1088,8),(1152,4),(1280,2),(2049,1),(2050,5),(2052,6),(2056,7),(2064,4),(2080,8),(2112,9),(2176,2),(2304,3)]
theorem ready1 : Ready s6_14 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨4464972974223862373948820946809984677798818564679161372253343751590218196677897787640412555779115314954112654830103913269521547264,11⟩
def b2 : List Entry := [(7,2),(25,1),(42,0),(196,1),(336,3),(3584,0),(12,10),(18,7),(20,0),(33,4),(36,6),(48,8),(65,0),(66,6),(72,2),(96,7),(129,6),(130,3),(136,9),(144,10),(160,5),(257,8),(258,4),(260,9),(264,5),(288,2),(384,0),(513,7),(514,5),(516,8),(520,4),(528,6),(544,3),(576,9),(640,2),(768,1),(1025,5),(1026,10),(1028,3),(1032,6),(1040,9),(1056,1),(1088,4),(1152,8),(1280,7),(2049,3),(2050,1),(2052,5),(2056,7),(2064,2),(2080,9),(2112,8),(2176,4),(2304,6)]
theorem ready2 : Ready s6_14 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s6_14 ban w := by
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
theorem colour : Solves s6_14 := by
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
end EFL13M33Three.Seven.Short6K14

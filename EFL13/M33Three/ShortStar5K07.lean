module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short5K7
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 332428693404455341158306064921444382
theorem blocked : conflict s5_7 ban = true := by decide +kernel
theorem sizes : (table s5_7).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨164755143843135023378134408677675527337650388484709040311717187919688168067499086886691094258327063952592343261297252607474911085638322837262210368599594369024,11⟩
def b0 : List Entry := [(7,0),(25,2),(42,1),(196,1),(1792,0),(12,4),(18,5),(20,3),(33,3),(36,2),(48,0),(65,6),(66,3),(72,10),(80,7),(96,8),(129,9),(130,6),(136,0),(144,8),(160,4),(257,10),(258,7),(260,5),(264,3),(272,6),(288,9),(320,4),(384,2),(513,1),(514,4),(516,8),(520,6),(528,9),(544,7),(576,5),(640,3),(1025,4),(1026,2),(1028,6),(1032,8),(1040,1),(1056,5),(1088,9),(1152,7),(2049,8),(2050,10),(2052,9),(2056,7),(2064,4),(2080,6),(2112,0),(2176,5),(2304,1),(2560,2),(3072,3)]
theorem ready0 : Ready s5_7 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨54918381281045463047708390642580864634696491221578829761589369274101985811684282730032720195772322152765202873472371649912681247945866926194857857025276116992,11⟩
def b1 : List Entry := [(7,0),(25,2),(42,1),(196,1),(1792,0),(12,3),(18,4),(20,6),(33,3),(36,2),(48,0),(65,6),(66,8),(72,5),(80,3),(96,9),(129,4),(130,5),(136,0),(144,7),(160,8),(257,8),(258,6),(260,5),(264,9),(272,1),(288,7),(320,4),(384,3),(513,1),(514,7),(516,4),(520,6),(528,8),(544,5),(576,2),(640,9),(1025,5),(1026,3),(1028,8),(1032,4),(1040,9),(1056,6),(1088,7),(1152,2),(2049,7),(2050,9),(2052,10),(2056,8),(2064,5),(2080,4),(2112,0),(2176,6),(2304,2),(2560,3),(3072,1)]
theorem ready1 : Ready s5_7 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨164755143843134828268850013928854233411353717355447699490277159861613362790775928121189848857219845489148297048012450606719549696224944728479157829126699614208,11⟩
def b2 : List Entry := [(7,0),(25,1),(42,2),(196,1),(1792,0),(12,3),(18,3),(20,2),(33,4),(36,5),(48,0),(65,3),(66,4),(72,0),(80,6),(96,8),(129,2),(130,6),(136,5),(144,7),(160,9),(257,5),(258,1),(260,7),(264,4),(272,9),(288,3),(320,10),(384,8),(513,6),(514,5),(516,4),(520,10),(528,8),(544,7),(576,9),(640,3),(1025,9),(1026,7),(1028,6),(1032,8),(1040,5),(1056,1),(1088,2),(1152,4),(2049,7),(2050,8),(2052,10),(2056,9),(2064,4),(2080,6),(2112,5),(2176,0),(2304,2),(2560,1),(3072,3)]
theorem ready2 : Ready s5_7 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s5_7 ban w := by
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
theorem colour : Solves s5_7 := by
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
end EFL13M33Three.Seven.Short5K7

module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short5K9
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 2723255856369299968157545661091249569822
theorem blocked : conflict s5_9 ban = true := by decide +kernel
theorem sizes : (table s5_9).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨4253773524866999966499920573893617855528462730891506813644991031591674374739996382611465254882479719815009961251538746922518970368,11⟩
def b0 : List Entry := [(7,1),(25,2),(42,0),(448,0),(3584,0),(12,8),(18,7),(20,0),(33,4),(36,3),(48,10),(65,3),(66,10),(68,2),(72,5),(80,6),(96,9),(129,9),(130,2),(132,6),(136,4),(144,5),(160,7),(257,7),(258,5),(260,4),(264,9),(272,8),(288,1),(513,6),(514,8),(516,9),(520,1),(528,4),(544,5),(576,7),(640,10),(768,3),(1025,8),(1026,9),(1028,5),(1032,7),(1040,3),(1056,6),(1088,4),(1152,1),(1280,2),(2049,5),(2050,4),(2052,7),(2056,10),(2064,1),(2080,2),(2112,8),(2176,3),(2304,6)]
theorem ready0 : Ready s5_9 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨1058704932032465361568936478807245275688112580682790610333837990080565462931428666461322247791550920885318148556033986601305505792,11⟩
def b1 : List Entry := [(7,1),(25,2),(42,0),(448,0),(3584,0),(12,9),(18,5),(20,0),(33,10),(36,8),(48,3),(65,9),(66,7),(68,6),(72,8),(80,4),(96,1),(129,8),(130,6),(132,3),(136,4),(144,1),(160,7),(257,4),(258,9),(260,5),(264,3),(272,6),(288,2),(513,3),(514,4),(516,2),(520,1),(528,8),(544,6),(576,5),(640,9),(768,7),(1025,6),(1026,3),(1028,4),(1032,10),(1040,7),(1056,9),(1088,2),(1152,5),(1280,8),(2049,5),(2050,8),(2052,7),(2056,6),(2064,9),(2080,4),(2112,3),(2176,2),(2304,1)]
theorem ready1 : Ready s5_9 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨793351777712318477186417919764064482799987006422564262993119157852348716653508698290825739590950275797134124573414615181887012864,10⟩
def b2 : List Entry := [(7,1),(25,2),(42,0),(448,0),(3584,0),(12,5),(18,6),(20,0),(33,3),(36,8),(48,4),(65,9),(66,8),(68,6),(72,7),(80,1),(96,5),(129,7),(130,5),(132,4),(136,3),(144,9),(160,2),(257,4),(258,9),(260,3),(264,6),(272,8),(288,7),(513,6),(514,4),(516,7),(520,9),(528,3),(544,1),(576,2),(640,8),(768,5),(1025,8),(1026,7),(1028,9),(1032,4),(1040,5),(1056,6),(1088,3),(1152,1),(1280,2),(2049,5),(2050,3),(2052,2),(2056,8),(2064,7),(2080,9),(2112,4),(2176,6),(2304,1)]
theorem ready2 : Ready s5_9 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s5_9 ban w := by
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
theorem colour : Solves s5_9 := by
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
end EFL13M33Three.Seven.Short5K9

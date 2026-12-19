module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short5K14
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 332428693403851099609436427720736798
theorem blocked : conflict s5_14 ban = true := by decide +kernel
theorem sizes : (table s5_14).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨164755143843135023378134408677675527337650391413285276008740124407823322701786530338510265457162273062283707069830282062749046237356278889862173692454973210624,11⟩
def b0 : List Entry := [(7,1),(25,0),(98,0),(168,1),(1792,0),(10,2),(12,8),(18,3),(20,6),(33,3),(36,2),(48,9),(65,9),(68,3),(72,6),(80,7),(129,8),(130,4),(132,7),(144,5),(192,2),(257,6),(258,7),(260,5),(264,3),(272,2),(288,10),(320,4),(384,9),(513,10),(514,6),(516,9),(520,4),(528,1),(544,5),(576,8),(640,3),(1025,2),(1026,5),(1028,4),(1032,7),(1040,8),(1056,6),(1088,1),(1152,10),(2049,7),(2050,9),(2052,0),(2056,10),(2064,4),(2080,8),(2112,5),(2176,6),(2304,1),(2560,2),(3072,3)]
theorem ready0 : Ready s5_14 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨54918381281045463047708390642580864634696476858268160330110965021776119442248180442374481161601411634910520481343837832754170217188210345176410390501749948416,11⟩
def b1 : List Entry := [(7,0),(25,1),(98,1),(168,2),(1792,0),(10,5),(12,3),(18,7),(20,5),(33,6),(36,4),(48,9),(65,8),(68,2),(72,4),(80,0),(129,7),(130,8),(132,9),(144,3),(192,6),(257,5),(258,4),(260,8),(264,9),(272,6),(288,3),(320,7),(384,1),(513,2),(514,6),(516,1),(520,7),(528,8),(544,5),(576,9),(640,4),(1025,4),(1026,10),(1028,7),(1032,6),(1040,2),(1056,8),(1088,3),(1152,5),(2049,10),(2050,9),(2052,6),(2056,8),(2064,4),(2080,7),(2112,5),(2176,0),(2304,2),(2560,3),(3072,1)]
theorem ready1 : Ready s5_14 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨164755143843135023378134408677675527337650387612328806684879103467882513172341767854364760088085038784530139408851622874099438763251600920626684162177701511168,11⟩
def b2 : List Entry := [(7,0),(25,1),(98,1),(168,0),(1792,0),(10,6),(12,5),(18,5),(20,3),(33,3),(36,10),(48,7),(65,4),(68,8),(72,2),(80,9),(129,2),(130,9),(132,6),(144,4),(192,3),(257,9),(258,4),(260,2),(264,3),(272,8),(288,5),(320,6),(384,7),(513,6),(514,3),(516,1),(520,7),(528,10),(544,4),(576,5),(640,8),(1025,5),(1026,10),(1028,9),(1032,4),(1040,2),(1056,6),(1088,7),(1152,1),(2049,7),(2050,8),(2052,4),(2056,10),(2064,6),(2080,9),(2112,0),(2176,5),(2304,1),(2560,2),(3072,3)]
theorem ready2 : Ready s5_14 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s5_14 ban w := by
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
theorem colour : Solves s5_14 := by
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
end EFL13M33Three.Seven.Short5K14

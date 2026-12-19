module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short5K6
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 40564823438543709502398370332702
theorem blocked : conflict s5_6 ban = true := by decide +kernel
theorem sizes : (table s5_6).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨402412899064173776215120050652226615367610144403260028566188804347818557420096916668146056757566287902126283380549770512158500242971281299865600,11⟩
def b0 : List Entry := [(7,2),(25,0),(42,1),(196,1),(832,0),(12,3),(18,3),(20,6),(33,9),(36,0),(48,2),(65,6),(66,8),(72,7),(80,4),(96,5),(129,3),(130,0),(136,10),(144,5),(160,4),(257,1),(258,7),(260,9),(264,5),(272,8),(288,6),(384,2),(513,7),(514,4),(516,5),(520,8),(528,9),(544,3),(640,6),(1025,10),(1026,5),(1028,4),(1032,6),(1040,7),(1056,8),(1088,2),(1152,9),(1280,3),(1536,1),(2049,5),(2050,6),(2052,10),(2056,9),(2064,1),(2080,7),(2112,3),(2176,8),(2304,4),(2560,2),(3072,0)]
theorem ready0 : Ready s5_6 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨109836762562091133399031450709726743787411195104617979617381329551110246267162622715263680545215722733806034228590795461939768908194791708994245357298219220992,11⟩
def b1 : List Entry := [(7,2),(25,1),(42,0),(196,1),(832,0),(12,3),(18,7),(20,0),(33,3),(36,10),(48,2),(65,7),(66,6),(72,8),(80,4),(96,9),(129,9),(130,8),(136,7),(144,6),(160,5),(257,4),(258,1),(260,7),(264,2),(272,5),(288,6),(384,3),(513,6),(514,3),(516,8),(520,5),(528,9),(544,4),(640,2),(1025,5),(1026,4),(1028,9),(1032,6),(1040,8),(1056,7),(1088,3),(1152,0),(1280,10),(1536,1),(2049,0),(2050,5),(2052,6),(2056,9),(2064,3),(2080,1),(2112,10),(2176,4),(2304,8),(2560,7),(3072,2)]
theorem ready1 : Ready s5_6 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨439347050248359290034107693923307854000228115978751174398122759255283206325739970692722870521888601800879970983687280534591804375848159974564890536109109411840,11⟩
def b2 : List Entry := [(7,2),(25,1),(42,0),(196,1),(832,0),(12,7),(18,8),(20,0),(33,3),(36,6),(48,2),(65,7),(66,6),(72,8),(80,4),(96,5),(129,8),(130,10),(136,3),(144,9),(160,4),(257,4),(258,1),(260,8),(264,5),(272,6),(288,9),(384,7),(513,5),(514,7),(516,4),(520,9),(528,3),(544,8),(640,2),(1025,0),(1026,4),(1028,9),(1032,10),(1040,7),(1056,1),(1088,2),(1152,5),(1280,3),(1536,6),(2049,6),(2050,9),(2052,10),(2056,4),(2064,5),(2080,7),(2112,3),(2176,0),(2304,2),(2560,1),(3072,8)]
theorem ready2 : Ready s5_6 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s5_6 ban w := by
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
theorem colour : Solves s5_6 := by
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
end EFL13M33Three.Seven.Short5K6

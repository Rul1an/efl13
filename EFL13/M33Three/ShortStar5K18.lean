module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short5K18
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 2722258976006603317441247501236945960990
theorem blocked : conflict s5_18 ban = true := by decide +kernel
theorem sizes : (table s5_18).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨1280404678840545854800806770668962413228279892636517857774690842986210797956602877149705407554608302750256980360018123718068646565714385040310272,11⟩
def b0 : List Entry := [(7,2),(25,0),(98,1),(896,0),(3200,1),(10,9),(12,7),(18,4),(20,3),(33,8),(36,10),(40,5),(48,9),(65,3),(68,0),(72,4),(80,6),(129,7),(130,3),(132,8),(136,10),(144,2),(160,6),(192,9),(257,9),(258,8),(260,1),(264,6),(272,7),(288,4),(320,5),(513,10),(514,7),(516,5),(520,8),(528,1),(544,3),(576,2),(1025,5),(1026,6),(1028,4),(1032,3),(1040,8),(1056,0),(1088,7),(1280,2),(1536,9),(2049,4),(2050,0),(2052,9),(2056,2),(2064,5),(2080,7),(2112,8),(2304,3),(2560,6)]
theorem ready0 : Ready s5_18 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨1012129412797765965583874288937327078431555713249206215799626896652956008218812507339975941577870919944057007341537920398643517470190397191880704,10⟩
def b1 : List Entry := [(7,1),(25,3),(98,0),(896,1),(3200,0),(10,6),(12,5),(18,4),(20,0),(33,4),(36,3),(40,1),(48,5),(65,8),(68,9),(72,2),(80,7),(129,5),(130,7),(132,4),(136,9),(144,2),(160,8),(192,6),(257,0),(258,5),(260,6),(264,8),(272,9),(288,7),(320,3),(513,7),(514,9),(516,8),(520,0),(528,6),(544,2),(576,4),(1025,9),(1026,8),(1028,7),(1032,4),(1040,1),(1056,6),(1088,5),(1280,2),(1536,3),(2049,6),(2050,3),(2052,2),(2056,7),(2064,8),(2080,9),(2112,1),(2304,4),(2560,5)]
theorem ready1 : Ready s5_18 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨1073101064171124019133018902612955973197224154777403725115857664101217871747456334549362620555052011370380211253890670838109263555157778627559424,12⟩
def b2 : List Entry := [(7,1),(25,2),(98,0),(896,1),(3200,0),(10,11),(12,7),(18,5),(20,8),(33,4),(36,3),(40,8),(48,6),(65,5),(68,2),(72,1),(80,7),(129,6),(130,3),(132,9),(136,5),(144,10),(160,7),(192,8),(257,8),(258,9),(260,4),(264,3),(272,0),(288,5),(320,6),(513,9),(514,6),(516,0),(520,10),(528,4),(544,2),(576,3),(1025,3),(1026,2),(1028,5),(1032,6),(1040,1),(1056,9),(1088,4),(1280,7),(1536,8),(2049,7),(2050,8),(2052,6),(2056,4),(2064,3),(2080,1),(2112,9),(2304,2),(2560,5)]
theorem ready2 : Ready s5_18 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s5_18 ban w := by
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
theorem colour : Solves s5_18 := by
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
end EFL13M33Three.Seven.Short5K18

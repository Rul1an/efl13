module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short5K0
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 4953573545879953541953667102
theorem blocked : conflict s5_0 ban = true := by decide +kernel
theorem sizes : (table s5_0).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨274591906405226059222523662007492315422890414061234328187663963990042383918702041275804540708966834468023984462612422809317655135761340513391731937522106761216,11⟩
def b0 : List Entry := [(7,3),(25,0),(42,1),(52,2),(448,0),(12,4),(18,4),(33,5),(65,7),(66,2),(68,10),(72,9),(80,1),(96,6),(129,6),(130,5),(132,9),(136,8),(144,10),(160,3),(257,9),(258,8),(260,6),(264,7),(272,5),(288,4),(513,4),(514,6),(516,0),(520,2),(528,3),(544,10),(576,5),(640,7),(768,1),(1025,2),(1026,0),(1028,8),(1032,10),(1040,6),(1056,7),(1088,4),(1152,1),(1280,3),(1536,9),(2049,1),(2050,10),(2052,7),(2056,6),(2064,9),(2080,0),(2112,3),(2176,4),(2304,2),(2560,8),(3072,5)]
theorem ready0 : Ready s5_0 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨219673525124181157114007906274143854215228735007279809293521027502732868078047702888859536190450973293621933867302183396757545966185560168564271695998374379520,11⟩
def b1 : List Entry := [(7,0),(25,2),(42,3),(52,1),(448,0),(12,4),(18,4),(33,5),(65,7),(66,10),(68,2),(72,8),(80,3),(96,6),(129,6),(130,7),(132,5),(136,9),(144,8),(160,4),(257,4),(258,5),(260,7),(264,1),(272,10),(288,9),(513,1),(514,6),(516,9),(520,5),(528,0),(544,10),(576,4),(640,3),(768,2),(1025,10),(1026,1),(1028,3),(1032,6),(1040,5),(1056,0),(1088,9),(1152,2),(1280,8),(1536,7),(2049,3),(2050,2),(2052,10),(2056,0),(2064,9),(2080,7),(2112,5),(2176,1),(2304,6),(2560,8),(3072,4)]
theorem ready1 : Ready s5_0 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨841408788952359016740815202024597895410378633375952131262055909570443631260466745553677306039009734378084302310082361066975465878594376689516544,11⟩
def b2 : List Entry := [(7,1),(25,2),(42,0),(52,3),(448,0),(12,5),(18,4),(33,4),(65,6),(66,7),(68,2),(72,8),(80,10),(96,5),(129,5),(130,8),(132,9),(136,4),(144,1),(160,6),(257,7),(258,5),(260,4),(264,3),(272,6),(288,9),(513,0),(514,10),(516,6),(520,9),(528,8),(544,2),(576,3),(640,7),(768,1),(1025,3),(1026,6),(1028,7),(1032,1),(1040,9),(1056,10),(1088,4),(1152,2),(1280,8),(1536,5),(2049,10),(2050,9),(2052,8),(2056,6),(2064,5),(2080,7),(2112,1),(2176,3),(2304,2),(2560,4),(3072,0)]
theorem ready2 : Ready s5_0 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s5_0 ban w := by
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
theorem colour : Solves s5_0 := by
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
end EFL13M33Three.Seven.Short5K0

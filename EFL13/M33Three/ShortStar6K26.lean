module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K26
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 24758801450114689814046851102
theorem blocked : conflict s6_26 ban = true := by decide +kernel
theorem sizes : (table s6_26).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨219673525124180901033072138167488333649419766612187584434311712366224320411688344050495171433704290895982181977863849091717114666039510254268781177527632658432,11⟩
def b0 : List Entry := [(7,2),(25,3),(98,1),(388,0),(552,0),(1168,1),(10,4),(12,8),(18,0),(20,4),(33,8),(36,7),(48,6),(65,6),(68,3),(72,7),(80,5),(129,4),(130,7),(136,2),(160,5),(192,8),(257,5),(258,6),(264,1),(272,7),(288,4),(320,2),(513,1),(514,5),(516,6),(528,9),(576,4),(640,10),(768,3),(1025,7),(1026,9),(1028,5),(1032,6),(1056,3),(1088,0),(1280,8),(1536,2),(2049,0),(2050,3),(2052,1),(2056,5),(2064,8),(2080,2),(2112,10),(2176,6),(2304,9),(2560,7),(3072,4)]
theorem ready0 : Ready s6_26 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨164755143843134681936886717868510875033268711274546993903208940071841654782522319258810342129626457278840913881803840370786433185889546301959367878054472843264,11⟩
def b1 : List Entry := [(7,3),(25,2),(98,0),(388,1),(552,1),(1168,0),(10,4),(12,0),(18,5),(20,4),(33,4),(36,7),(48,9),(65,1),(68,8),(72,6),(80,3),(129,5),(130,6),(136,7),(160,8),(192,4),(257,0),(258,8),(264,3),(272,7),(288,2),(320,5),(513,7),(514,2),(516,5),(528,10),(576,9),(640,3),(768,6),(1025,8),(1026,7),(1028,10),(1032,5),(1056,6),(1088,2),(1280,9),(1536,4),(2049,6),(2050,1),(2052,9),(2056,10),(2064,8),(2080,5),(2112,7),(2176,2),(2304,4),(2560,0),(3072,3)]
theorem ready1 : Ready s6_26 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨384428668967315729301922152089508369494405378594526231108783369461634926579618267218717369390360426134415265994752689408908000850714734790888237772208846405632,11⟩
def b2 : List Entry := [(7,3),(25,2),(98,1),(388,0),(552,0),(1168,1),(10,7),(12,1),(18,8),(20,4),(33,6),(36,8),(48,5),(65,0),(68,2),(72,9),(80,7),(129,4),(130,10),(136,3),(160,7),(192,8),(257,5),(258,2),(264,8),(272,6),(288,3),(320,4),(513,1),(514,6),(516,10),(528,3),(576,5),(640,9),(768,7),(1025,8),(1026,0),(1028,9),(1032,5),(1056,4),(1088,6),(1280,10),(1536,2),(2049,9),(2050,4),(2052,6),(2056,10),(2064,0),(2080,2),(2112,3),(2176,5),(2304,1),(2560,8),(3072,7)]
theorem ready2 : Ready s6_26 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w3 : Ink := ⟨54918381281046938561671625938651417270568715273203541671752704884445328420027164949908137348121426728372741131272053808107044544016297205296206620698020413440,11⟩
def b3 : List Entry := [(7,5),(25,1),(98,1),(388,1),(552,0),(1168,0),(10,4),(12,2),(18,2),(20,10),(33,8),(36,4),(48,3),(65,7),(68,9),(72,3),(80,6),(129,3),(130,6),(136,9),(160,2),(192,8),(257,9),(258,0),(264,8),(272,4),(288,7),(320,5),(513,4),(514,7),(516,6),(528,8),(576,2),(640,5),(768,3),(1025,6),(1026,3),(1028,7),(1032,5),(1056,10),(1088,4),(1280,2),(1536,9),(2049,2),(2050,8),(2052,3),(2056,7),(2064,9),(2080,5),(2112,0),(2176,4),(2304,6),(2560,10),(3072,1)]
theorem ready3 : Ready s6_26 ban w3 :=
  prepare b3 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2,w3]
theorem ready : ∀ w ∈ books, Ready s6_26 ban w := by
  intro w hw
  simp only [books,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact ready0
  · exact ready1
  · exact ready2
  · exact ready3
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
theorem colour : Solves s6_26 := by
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
end EFL13M33Three.Seven.Short6K26

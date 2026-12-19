module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K29
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 2722258935431880590413919458891793842206
theorem blocked : conflict s6_29 ban = true := by decide +kernel
theorem sizes : (table s6_29).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨853603119227031305455030265232555840573210613777794658491937613483909516841016053590825367933362316996235837656889067528714251549120365692190720,10⟩
def b0 : List Entry := [(7,3),(25,2),(98,0),(388,1),(552,1),(3200,0),(10,4),(12,0),(18,7),(20,5),(33,5),(36,6),(48,4),(65,1),(68,2),(72,6),(80,9),(129,4),(130,5),(136,7),(144,6),(160,8),(192,3),(257,9),(258,6),(264,8),(272,0),(288,7),(320,4),(513,0),(514,2),(516,7),(528,3),(576,8),(640,9),(768,5),(1025,7),(1026,1),(1028,4),(1032,3),(1040,8),(1056,9),(1088,5),(1280,2),(1536,6),(2049,6),(2050,8),(2052,9),(2056,5),(2064,1),(2080,2),(2112,7),(2304,3),(2560,4)]
theorem ready0 : Ready s6_29 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨1073101064171124506516363572287529585139113828245337538998868991809827081357843686509972026055687972987389178121715277531538655490191010189803520,11⟩
def b1 : List Entry := [(7,3),(25,2),(98,0),(388,1),(552,1),(3200,0),(10,4),(12,0),(18,5),(20,8),(33,9),(36,6),(48,7),(65,10),(68,4),(72,3),(80,1),(129,4),(130,8),(136,7),(144,6),(160,5),(192,2),(257,6),(258,7),(264,9),(272,0),(288,8),(320,5),(513,0),(514,6),(516,2),(528,3),(576,7),(640,9),(768,4),(1025,7),(1026,1),(1028,9),(1032,5),(1040,4),(1056,3),(1088,6),(1280,2),(1536,8),(2049,1),(2050,2),(2052,7),(2056,6),(2064,9),(2080,4),(2112,8),(2304,3),(2560,5)]
theorem ready1 : Ready s6_29 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1]
theorem ready : ∀ w ∈ books, Ready s6_29 ban w := by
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
theorem colour : Solves s6_29 := by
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
end EFL13M33Three.Seven.Short6K29

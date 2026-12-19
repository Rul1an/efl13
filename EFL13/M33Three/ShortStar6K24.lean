module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K24
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 332307003897989347160759414479536158
theorem blocked : conflict s6_24 ban = true := by decide +kernel
theorem sizes : (table s6_24).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨274591906405225949473551189960167478952352787008701671509467608893115095943489916674785801014345984849606726604666082271896042109933460261068870584408301633536,11⟩
def b0 : List Entry := [(7,2),(25,1),(98,0),(388,0),(168,2),(1552,0),(10,4),(12,9),(18,5),(20,8),(33,8),(36,10),(48,6),(65,7),(68,1),(72,3),(80,4),(129,10),(130,6),(144,7),(192,5),(257,4),(258,8),(264,7),(272,3),(288,5),(320,9),(513,3),(514,1),(516,4),(520,5),(544,7),(576,2),(640,9),(768,6),(1025,9),(1026,7),(1028,3),(1032,6),(1056,4),(1088,8),(1152,1),(1280,2),(2049,0),(2050,3),(2052,7),(2056,10),(2064,2),(2080,9),(2112,6),(2176,4),(2304,1),(2560,8),(3072,5)]
theorem ready0 : Ready s6_24 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨329510287686271217411975185856255658974174376292554409093773205056692754936345089677038192645296273118617044605269490090607674086652314008648054171537261985792,11⟩
def b1 : List Entry := [(7,2),(25,1),(98,0),(388,0),(168,2),(1552,0),(10,3),(12,10),(18,7),(20,6),(33,9),(36,4),(48,8),(65,7),(68,1),(72,6),(80,4),(129,6),(130,8),(144,5),(192,3),(257,4),(258,6),(264,5),(272,3),(288,1),(320,9),(513,3),(514,1),(516,9),(520,7),(544,5),(576,8),(640,4),(768,2),(1025,5),(1026,4),(1028,3),(1032,9),(1056,10),(1088,2),(1152,7),(1280,8),(2049,0),(2050,9),(2052,8),(2056,4),(2064,2),(2080,3),(2112,5),(2176,1),(2304,7),(2560,10),(3072,6)]
theorem ready1 : Ready s6_24 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨384428668967314339148270839501949886792287324260950104527291623519968652062291829822444830278125419674409783982946996235262089003247769998429140374137223512064,11⟩
def b2 : List Entry := [(7,2),(25,1),(98,0),(388,0),(168,2),(1552,0),(10,4),(12,8),(18,5),(20,6),(33,3),(36,5),(48,7),(65,8),(68,4),(72,7),(80,3),(129,5),(130,1),(144,8),(192,9),(257,7),(258,3),(264,6),(272,4),(288,1),(320,2),(513,10),(514,6),(516,7),(520,3),(544,9),(576,5),(640,4),(768,8),(1025,4),(1026,10),(1028,3),(1032,5),(1056,8),(1088,1),(1152,6),(1280,9),(2049,9),(2050,8),(2052,10),(2056,0),(2064,2),(2080,4),(2112,6),(2176,3),(2304,5),(2560,1),(3072,7)]
theorem ready2 : Ready s6_24 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w3 : Ink := ⟨274591906405224973927129216212597879888466651737779197977934367446982115455269784028186851394349283653739890811476467479482804299920867180046665004308071710720,11⟩
def b3 : List Entry := [(7,2),(25,1),(98,0),(388,0),(168,2),(1552,0),(10,8),(12,4),(18,5),(20,8),(33,3),(36,6),(48,7),(65,4),(68,1),(72,7),(80,3),(129,7),(130,9),(144,6),(192,5),(257,8),(258,6),(264,3),(272,4),(288,5),(320,9),(513,9),(514,4),(516,5),(520,6),(544,8),(576,2),(640,1),(768,7),(1025,6),(1026,3),(1028,7),(1032,9),(1056,1),(1088,8),(1152,4),(1280,2),(2049,0),(2050,7),(2052,9),(2056,10),(2064,2),(2080,4),(2112,6),(2176,8),(2304,1),(2560,3),(3072,5)]
theorem ready3 : Ready s6_24 ban w3 :=
  prepare b3 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2,w3]
theorem ready : ∀ w ∈ books, Ready s6_24 ban w := by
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
theorem colour : Solves s6_24 := by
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
end EFL13M33Three.Seven.Short6K24

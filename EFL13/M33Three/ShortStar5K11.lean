module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short5K11
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 4951760821224346242490187806
theorem blocked : conflict s5_11 ban = true := by decide +kernel
theorem sizes : (table s5_11).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨274591906405224705651863173435484040335353890748972637326830031350839956984192179302614098004281302110425403541592520061837382451937711585673538725988498669568,11⟩
def b0 : List Entry := [(7,1),(25,2),(98,2),(388,0),(552,0),(10,5),(12,7),(18,3),(20,5),(33,4),(36,8),(48,6),(65,0),(68,4),(72,9),(80,1),(129,8),(130,6),(136,1),(144,10),(160,5),(192,3),(257,5),(258,9),(264,10),(272,4),(288,3),(320,7),(513,3),(514,4),(516,6),(528,7),(576,5),(640,2),(768,8),(1025,7),(1026,8),(1028,3),(1032,4),(1040,0),(1056,1),(1088,6),(1152,9),(1280,2),(1536,10),(2049,10),(2050,0),(2052,2),(2056,3),(2064,9),(2080,7),(2112,8),(2176,4),(2304,6),(2560,1),(3072,5)]
theorem ready0 : Ready s5_11 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨54918381281045316715745094582158983384414698703579602585488964900809500413746888362891693684875950115195291924537066437276117188179692041507376709863068401664,11⟩
def b1 : List Entry := [(7,1),(25,2),(98,2),(388,0),(552,0),(10,3),(12,8),(18,0),(20,6),(33,4),(36,7),(48,5),(65,10),(68,4),(72,7),(80,9),(129,7),(130,6),(136,1),(144,4),(160,9),(192,3),(257,3),(258,10),(264,6),(272,1),(288,8),(320,5),(513,6),(514,7),(516,5),(528,3),(576,1),(640,8),(768,9),(1025,0),(1026,5),(1028,2),(1032,9),(1040,8),(1056,3),(1088,6),(1152,10),(1280,7),(1536,4),(2049,8),(2050,9),(2052,3),(2056,10),(2064,7),(2080,6),(2112,0),(2176,5),(2304,4),(2560,2),(3072,1)]
theorem ready1 : Ready s5_11 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨2012064495320856799384022941577758009195943679416299808209974404746058268383763506364592267942501747134636099646481502811789971773733124119199744,11⟩
def b2 : List Entry := [(7,1),(25,0),(98,0),(388,0),(552,1),(10,3),(12,8),(18,6),(20,5),(33,8),(36,7),(48,3),(65,4),(68,6),(72,10),(80,2),(129,9),(130,4),(136,2),(144,7),(160,5),(192,3),(257,10),(258,5),(264,7),(272,4),(288,6),(320,1),(513,3),(514,8),(516,4),(528,9),(576,7),(640,6),(768,2),(1025,6),(1026,7),(1028,3),(1032,4),(1040,10),(1056,2),(1088,9),(1152,1),(1280,8),(1536,5),(2049,7),(2050,9),(2052,2),(2056,6),(2064,1),(2080,4),(2112,5),(2176,8),(2304,3),(2560,10),(3072,0)]
theorem ready2 : Ready s5_11 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s5_11 ban w := by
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
theorem colour : Solves s5_11 := by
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
end EFL13M33Three.Seven.Short5K11

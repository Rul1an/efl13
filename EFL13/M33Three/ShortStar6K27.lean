module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K27
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 2722258935372459468529085896825091014686
theorem blocked : conflict s6_27 ban = true := by decide +kernel
theorem sizes : (table s6_27).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨1231627357741858051078885352093178240784177338217752441868364358214619863420280588394729028301825261121905142198614706851636500279265116587819008,10⟩
def b0 : List Entry := [(7,1),(25,2),(98,2),(388,0),(552,0),(3088,0),(10,8),(12,6),(18,4),(20,7),(33,3),(36,8),(48,6),(65,0),(68,5),(72,3),(80,9),(129,6),(130,7),(136,5),(144,3),(160,4),(192,8),(257,4),(258,6),(264,7),(272,5),(288,9),(320,1),(513,7),(514,9),(516,2),(528,8),(576,4),(640,1),(768,3),(1025,9),(1026,3),(1028,4),(1032,1),(1056,7),(1088,6),(1152,2),(1280,8),(1536,5),(2049,8),(2050,5),(2052,3),(2056,4),(2080,1),(2112,7),(2176,9),(2304,2),(2560,6)]
theorem ready0 : Ready s6_27 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨987740752248421201325162039150885537564272197409657721975511751171912422459475153885300402860246496669558509209406557419818259556980171408932864,10⟩
def b1 : List Entry := [(7,1),(25,2),(98,2),(388,0),(552,0),(3088,0),(10,8),(12,6),(18,4),(20,7),(33,3),(36,8),(48,5),(65,0),(68,5),(72,3),(80,9),(129,5),(130,6),(136,7),(144,3),(160,9),(192,1),(257,6),(258,7),(264,5),(272,8),(288,1),(320,4),(513,7),(514,9),(516,2),(528,6),(576,8),(640,4),(768,3),(1025,8),(1026,5),(1028,3),(1032,4),(1056,6),(1088,7),(1152,2),(1280,9),(1536,1),(2049,9),(2050,3),(2052,4),(2056,1),(2080,7),(2112,6),(2176,8),(2304,2),(2560,5)]
theorem ready1 : Ready s6_27 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1]
theorem ready : ∀ w ∈ books, Ready s6_27 ban w := by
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
theorem colour : Solves s6_27 := by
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
end EFL13M33Three.Seven.Short6K27

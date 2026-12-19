module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K5
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 332307003905243123025036107130781726
theorem blocked : conflict s6_5 ban = true := by decide +kernel
theorem sizes : (table s6_5).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨384428668967315314694692813251945571838529194899644414741682948811448469890114863195147348381659032141951933159937436943136194401104506949118987646234278232064,11⟩
def b0 : List Entry := [(7,0),(25,3),(42,1),(84,1),(416,0),(1600,0),(12,7),(18,6),(33,2),(36,8),(48,7),(65,7),(66,5),(72,8),(96,6),(129,9),(130,2),(132,6),(136,4),(144,10),(192,3),(257,6),(258,8),(260,3),(264,5),(272,2),(320,4),(513,4),(514,3),(516,10),(520,2),(528,9),(544,5),(640,1),(768,7),(1025,10),(1026,9),(1028,2),(1032,6),(1040,8),(1056,4),(1152,5),(1280,1),(2049,1),(2050,4),(2052,5),(2056,10),(2064,0),(2080,3),(2112,2),(2176,8),(2304,9),(2560,6),(3072,7)]
theorem ready0 : Ready s6_5 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨494265431529405460352972015534484298380208730786669240172357767384210136163076156446246038836732320690567205214636848830562905491889751397307000792738493890560,11⟩
def b1 : List Entry := [(7,0),(25,3),(42,1),(84,1),(416,0),(1600,0),(12,6),(18,8),(33,6),(36,8),(48,7),(65,2),(66,7),(72,8),(96,5),(129,8),(130,2),(132,10),(136,9),(144,4),(192,6),(257,9),(258,3),(260,7),(264,5),(272,2),(320,4),(513,10),(514,4),(516,2),(520,7),(528,6),(544,3),(640,5),(768,1),(1025,1),(1026,6),(1028,3),(1032,2),(1040,5),(1056,4),(1152,7),(1280,8),(2049,7),(2050,5),(2052,4),(2056,0),(2064,10),(2080,2),(2112,3),(2176,1),(2304,6),(2560,8),(3072,9)]
theorem ready1 : Ready s6_5 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨494265431529405850571540805033908543126094540668937043055062625629772618824810159357367949646535857780694801084036630978129516900636502517310302120662241640448,11⟩
def b2 : List Entry := [(7,3),(25,0),(42,1),(84,1),(416,0),(1600,0),(12,2),(18,9),(33,7),(36,8),(48,5),(65,2),(66,8),(72,7),(96,6),(129,10),(130,7),(132,9),(136,4),(144,3),(192,5),(257,6),(258,5),(260,10),(264,9),(272,2),(320,4),(513,5),(514,2),(516,6),(520,8),(528,7),(544,4),(640,1),(768,3),(1025,8),(1026,4),(1028,5),(1032,6),(1040,10),(1056,3),(1152,2),(1280,1),(2049,1),(2050,6),(2052,0),(2056,5),(2064,4),(2080,2),(2112,3),(2176,8),(2304,7),(2560,10),(3072,9)]
theorem ready2 : Ready s6_5 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s6_5 ban w := by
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
theorem colour : Solves s6_5 := by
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
end EFL13M33Three.Seven.Short6K5

module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short5K3
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 40579674487774783428891678785566
theorem blocked : conflict s5_3 ban = true := by decide +kernel
theorem sizes : (table s5_3).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨646299504557608849727320567429923633936537151003580689991148312132551225607433619367063829700466553019599675890206631141131373852890755463380992,11⟩
def b0 : List Entry := [(7,2),(25,1),(42,0),(84,0),(896,0),(12,4),(18,9),(33,3),(36,8),(48,7),(65,5),(66,7),(72,6),(96,9),(129,6),(130,5),(132,3),(136,9),(144,8),(160,4),(192,1),(257,8),(258,4),(260,7),(264,10),(272,5),(288,2),(320,3),(513,9),(514,1),(516,10),(520,7),(528,4),(544,6),(576,2),(1025,4),(1026,3),(1028,6),(1032,2),(1040,10),(1056,1),(1088,8),(1152,7),(1280,9),(1536,5),(2049,7),(2050,10),(2052,9),(2056,8),(2064,6),(2080,5),(2112,4),(2176,2),(2304,1),(2560,3),(3072,0)]
theorem ready0 : Ready s5_3 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨1207238697192514050387413084774246833692635969968281640695605000420996847943076449386973013482170490974757738609858492489937958730042268592373760,11⟩
def b1 : List Entry := [(7,1),(25,2),(42,0),(84,0),(896,0),(12,4),(18,8),(33,5),(36,2),(48,6),(65,3),(66,6),(72,10),(96,8),(129,7),(130,4),(132,6),(136,1),(144,5),(160,3),(192,9),(257,6),(258,7),(260,5),(264,8),(272,3),(288,9),(320,4),(513,9),(514,2),(516,8),(520,5),(528,4),(544,1),(576,7),(1025,8),(1026,10),(1028,9),(1032,6),(1040,7),(1056,4),(1088,5),(1152,2),(1280,1),(1536,3),(2049,4),(2050,5),(2052,3),(2056,9),(2064,10),(2080,7),(2112,1),(2176,8),(2304,2),(2560,6),(3072,0)]
theorem ready1 : Ready s5_3 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨1390153651312593799697199138053963017493787805816809044099310343720198579931151789145353056445597197909190941828171931108250668816016997692211200,11⟩
def b2 : List Entry := [(7,2),(25,1),(42,0),(84,0),(896,0),(12,5),(18,4),(33,5),(36,9),(48,2),(65,3),(66,10),(72,7),(96,6),(129,6),(130,5),(132,4),(136,9),(144,8),(160,7),(192,1),(257,7),(258,6),(260,8),(264,4),(272,9),(288,3),(320,2),(513,8),(514,9),(516,1),(520,3),(528,5),(544,10),(576,4),(1025,9),(1026,8),(1028,10),(1032,6),(1040,7),(1056,4),(1088,5),(1152,3),(1280,1),(1536,2),(2049,4),(2050,1),(2052,6),(2056,10),(2064,3),(2080,8),(2112,9),(2176,2),(2304,5),(2560,7),(3072,0)]
theorem ready2 : Ready s5_3 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w3 : Ink := ⟨646299504557608849727320567429923633936537155927965302117043358576495281295881323648598844393875668052444139993949277331520291122151710828527616,11⟩
def b3 : List Entry := [(7,2),(25,1),(42,0),(84,0),(896,0),(12,5),(18,4),(33,5),(36,9),(48,6),(65,3),(66,9),(72,6),(96,7),(129,6),(130,10),(132,1),(136,4),(144,5),(160,3),(192,8),(257,8),(258,5),(260,10),(264,3),(272,7),(288,2),(320,4),(513,7),(514,8),(516,4),(520,9),(528,10),(544,1),(576,2),(1025,4),(1026,3),(1028,6),(1032,10),(1040,2),(1056,8),(1088,1),(1152,7),(1280,9),(1536,5),(2049,10),(2050,6),(2052,8),(2056,7),(2064,9),(2080,4),(2112,5),(2176,2),(2304,1),(2560,3),(3072,0)]
theorem ready3 : Ready s5_3 ban w3 :=
  prepare b3 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2,w3]
theorem ready : ∀ w ∈ books, Ready s5_3 ban w := by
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
theorem colour : Solves s5_3 := by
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
end EFL13M33Three.Seven.Short5K3

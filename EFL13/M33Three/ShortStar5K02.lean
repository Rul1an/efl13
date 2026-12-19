module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short5K2
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 4951760599881396567012458526
theorem blocked : conflict s5_2 ban = true := by decide +kernel
theorem sizes : (table s5_2).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨54918381281046133735873497594188455898623557819749307061548407683496198746202310664134269378755498716301638725032478459066830826165425148170750701409063141376,11⟩
def b0 : List Entry := [(7,2),(25,3),(42,1),(84,0),(416,0),(12,4),(18,4),(33,8),(36,7),(48,6),(65,1),(66,8),(72,9),(96,5),(129,7),(130,3),(132,8),(136,2),(144,5),(192,6),(257,6),(258,5),(260,1),(264,7),(272,9),(320,4),(513,4),(514,0),(516,9),(520,5),(528,1),(544,2),(576,3),(640,10),(768,8),(1025,0),(1026,6),(1028,5),(1032,8),(1040,10),(1056,4),(1088,2),(1152,9),(1280,3),(1536,7),(2049,5),(2050,9),(2052,10),(2056,0),(2064,8),(2080,3),(2112,7),(2176,4),(2304,2),(2560,6),(3072,1)]
theorem ready0 : Ready s5_2 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨1646234587080700466048505939706494365862926342087755006725889442165892281526191677891573803354892817130931593952247436786069307169519578473562112,11⟩
def b1 : List Entry := [(7,3),(25,2),(42,1),(84,0),(416,0),(12,4),(18,5),(33,7),(36,6),(48,8),(65,1),(66,7),(72,8),(96,5),(129,8),(130,9),(132,2),(136,3),(144,4),(192,6),(257,6),(258,8),(260,5),(264,7),(272,9),(320,4),(513,0),(514,6),(516,9),(520,5),(528,10),(544,4),(576,2),(640,1),(768,3),(1025,4),(1026,10),(1028,8),(1032,9),(1040,6),(1056,2),(1088,3),(1152,5),(1280,1),(1536,7),(2049,5),(2050,4),(2052,10),(2056,6),(2064,1),(2080,3),(2112,9),(2176,7),(2304,2),(2560,8),(3072,0)]
theorem ready1 : Ready s5_2 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨54918381281046548343102836440310246623948863586646445506177068220527005076318076663551995991744767826418566312454788366342466198675352245019441856882547884032,11⟩
def b2 : List Entry := [(7,2),(25,3),(42,1),(84,0),(416,0),(12,4),(18,6),(33,6),(36,7),(48,8),(65,1),(66,8),(72,9),(96,5),(129,7),(130,9),(132,8),(136,2),(144,1),(192,4),(257,8),(258,4),(260,3),(264,5),(272,9),(320,6),(513,4),(514,7),(516,6),(520,0),(528,10),(544,2),(576,3),(640,5),(768,1),(1025,5),(1026,0),(1028,10),(1032,8),(1040,4),(1056,3),(1088,7),(1152,6),(1280,2),(1536,9),(2049,0),(2050,10),(2052,9),(2056,6),(2064,5),(2080,4),(2112,2),(2176,3),(2304,7),(2560,8),(3072,1)]
theorem ready2 : Ready s5_2 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s5_2 ban w := by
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
theorem colour : Solves s5_2 := by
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
end EFL13M33Three.Seven.Short5K2

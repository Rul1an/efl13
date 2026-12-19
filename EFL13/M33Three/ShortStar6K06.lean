module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K6
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 332307033608550510956474929661526046
theorem blocked : conflict s6_6 ban = true := by decide +kernel
theorem sizes : (table s6_6).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨439347050248359607086694835389887934217132693266170000867804702434780841940264520312923506226638150607229343823636570194401891398955752746932913885900569575424,11⟩
def b0 : List Entry := [(7,1),(25,2),(42,3),(84,0),(416,1),(1664,0),(12,6),(18,5),(33,0),(36,9),(48,4),(65,3),(66,8),(72,9),(96,2),(129,8),(130,6),(132,7),(136,4),(144,3),(192,5),(257,6),(258,9),(260,5),(264,8),(272,7),(320,4),(513,5),(514,4),(516,8),(520,1),(528,6),(544,10),(576,7),(768,2),(1025,7),(1026,2),(1028,4),(1032,10),(1040,1),(1056,5),(1088,6),(1280,3),(2049,4),(2050,7),(2052,10),(2056,5),(2064,9),(2080,6),(2112,1),(2176,2),(2304,0),(2560,3),(3072,8)]
theorem ready0 : Ready s6_6 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨274591906405225949473551189961637752042106299878849861974341446414923534699159533021286544327990581023934481101590677245129538465511235198388973480430876491776,11⟩
def b1 : List Entry := [(7,2),(25,1),(42,0),(84,0),(416,1),(1664,0),(12,5),(18,3),(33,8),(36,3),(48,10),(65,4),(66,7),(72,9),(96,5),(129,5),(130,6),(132,7),(136,4),(144,8),(192,3),(257,7),(258,8),(260,9),(264,10),(272,6),(320,2),(513,6),(514,9),(516,4),(520,3),(528,7),(544,2),(576,1),(768,5),(1025,3),(1026,1),(1028,6),(1032,2),(1040,9),(1056,7),(1088,8),(1280,4),(2049,0),(2050,10),(2052,1),(2056,7),(2064,4),(2080,9),(2112,6),(2176,2),(2304,3),(2560,8),(3072,5)]
theorem ready1 : Ready s6_6 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨219673525124181461972264773072123087525070631605894424693191808855916371253004592365044581510581201324315564146872461860572123044192046173642502772325554847744,11⟩
def b2 : List Entry := [(7,1),(25,2),(42,3),(84,0),(416,1),(1664,0),(12,4),(18,10),(33,8),(36,9),(48,7),(65,4),(66,2),(72,9),(96,6),(129,5),(130,8),(132,7),(136,6),(144,4),(192,3),(257,7),(258,4),(260,6),(264,0),(272,8),(320,5),(513,3),(514,6),(516,5),(520,7),(528,1),(544,4),(576,8),(768,2),(1025,6),(1026,5),(1028,8),(1032,1),(1040,9),(1056,2),(1088,7),(1280,3),(2049,0),(2050,7),(2052,3),(2056,8),(2064,6),(2080,5),(2112,1),(2176,2),(2304,9),(2560,10),(3072,4)]
theorem ready2 : Ready s6_6 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s6_6 ban w := by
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
theorem colour : Solves s6_6 := by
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
end EFL13M33Three.Seven.Short6K6

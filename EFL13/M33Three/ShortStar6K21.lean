module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K21
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 996921051317115576881700408117084190
theorem blocked : conflict s6_21 ban = true := by decide +kernel
theorem sizes : (table s6_21).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨494265431529403899478696857534128372482967663039929647055528936138282612189381960718871854215922830251868205788612512121273442401633917561255139214015371149312,10⟩
def b0 : List Entry := [(7,2),(25,1),(42,0),(448,2),(1600,0),(2688,1),(12,9),(18,3),(20,0),(33,3),(36,6),(48,7),(65,4),(66,1),(68,5),(72,3),(80,6),(96,9),(129,0),(130,6),(132,4),(136,5),(144,9),(160,8),(257,7),(258,9),(260,1),(264,8),(272,5),(288,4),(513,8),(514,4),(516,7),(520,6),(528,2),(544,5),(768,3),(1025,5),(1026,7),(1028,8),(1032,2),(1040,4),(1056,1),(1152,3),(1280,6),(2049,6),(2050,5),(2052,3),(2056,4),(2064,8),(2080,2),(2112,7),(2304,0),(3072,9)]
theorem ready0 : Ready s6_21 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨384428668967314144038986444750185339001235457546555157260234847598539241457125239596587521942952149824810490387020204883419954524323108283276079950160156688384,10⟩
def b1 : List Entry := [(7,2),(25,1),(42,0),(448,1),(1600,2),(2688,0),(12,7),(18,3),(20,6),(33,9),(36,5),(48,2),(65,6),(66,7),(68,0),(72,5),(80,8),(96,4),(129,7),(130,5),(132,4),(136,2),(144,9),(160,3),(257,4),(258,8),(260,3),(264,6),(272,0),(288,7),(513,3),(514,6),(516,8),(520,4),(528,7),(544,1),(768,9),(1025,0),(1026,1),(1028,9),(1032,3),(1040,4),(1056,8),(1152,6),(1280,5),(2049,8),(2050,4),(2052,1),(2056,9),(2064,5),(2080,6),(2112,3),(2304,2),(3072,7)]
theorem ready1 : Ready s6_21 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1]
theorem ready : ∀ w ∈ books, Ready s6_21 ban w := by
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
theorem colour : Solves s6_21 := by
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
end EFL13M33Three.Seven.Short6K21

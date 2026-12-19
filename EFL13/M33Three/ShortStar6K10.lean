module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K10
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 9905334440972302385640816670
theorem blocked : conflict s6_10 ban = true := by decide +kernel
theorem sizes : (table s6_10).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨54918381281045560602350588020346333620321070003775102249177612894305607367523431556856823181218555053227209669189081506368970148129928005301602790825211723776,11⟩
def b0 : List Entry := [(7,3),(25,1),(42,2),(196,1),(336,0),(672,0),(12,6),(18,5),(20,4),(33,5),(36,7),(48,10),(65,4),(66,9),(72,8),(96,3),(129,8),(130,7),(136,5),(144,6),(257,2),(258,1),(260,8),(264,3),(288,9),(384,4),(513,9),(514,6),(516,5),(520,4),(528,2),(576,10),(768,7),(1025,0),(1026,10),(1028,2),(1032,7),(1040,9),(1056,4),(1088,6),(1152,3),(1280,5),(1536,8),(2049,10),(2050,4),(2052,9),(2056,0),(2064,7),(2080,8),(2112,5),(2176,2),(2304,6),(2560,3),(3072,1)]
theorem ready0 : Ready s6_10 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨274591906405224888566817293513107817201597767795010297576395039457373134976297923417983231607903296754873548035294398962145357774451481803143497335870824906752,11⟩
def b1 : List Entry := [(7,3),(25,1),(42,2),(196,1),(336,0),(672,0),(12,0),(18,7),(20,2),(33,5),(36,9),(48,6),(65,4),(66,6),(72,5),(96,7),(129,7),(130,5),(136,6),(144,8),(257,2),(258,9),(260,5),(264,3),(288,8),(384,4),(513,6),(514,1),(516,8),(520,4),(528,5),(576,3),(768,7),(1025,0),(1026,8),(1028,6),(1032,7),(1040,3),(1056,4),(1088,10),(1152,2),(1280,1),(1536,9),(2049,10),(2050,0),(2052,7),(2056,8),(2064,4),(2080,1),(2112,9),(2176,3),(2304,6),(2560,2),(3072,5)]
theorem ready1 : Ready s6_10 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨329510287686269571177388105157113668554587307625142193041809555472065504232588193005098391837674087044349316002826312919124815778441596775660701428009626763264,11⟩
def b2 : List Entry := [(7,3),(25,1),(42,2),(196,1),(336,0),(672,0),(12,7),(18,6),(20,4),(33,8),(36,5),(48,7),(65,5),(66,4),(72,8),(96,10),(129,7),(130,5),(136,6),(144,8),(257,2),(258,1),(260,9),(264,3),(288,6),(384,4),(513,6),(514,10),(516,2),(520,4),(528,3),(576,7),(768,8),(1025,4),(1026,7),(1028,8),(1032,0),(1040,10),(1056,1),(1088,3),(1152,2),(1280,5),(1536,9),(2049,10),(2050,8),(2052,0),(2056,5),(2064,2),(2080,4),(2112,9),(2176,3),(2304,7),(2560,1),(3072,6)]
theorem ready2 : Ready s6_10 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s6_10 ban w := by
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
theorem colour : Solves s6_10 := by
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
end EFL13M33Three.Seven.Short6K10

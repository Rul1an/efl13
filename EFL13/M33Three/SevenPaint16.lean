module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case16
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 4953576055357801589743092038
theorem blocked : conflict s7_16 ban = true := by decide +kernel
theorem sizes : (table s7_16).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨54918381281045353298735918600281491984752842071811040411792088777692168438451966148124184112374985680631864801502718615713566853661578105649649086006698672128,10⟩
def b0 : List Entry := [(69,2),(530,1),(168,2),(259,0),(1036,0),(2096,0),(448,1),(6,7),(9,8),(10,9),(17,7),(20,5),(24,6),(33,1),(34,4),(36,3),(66,8),(72,5),(80,3),(96,7),(129,3),(130,5),(132,8),(144,4),(260,6),(264,4),(272,2),(288,9),(513,6),(516,4),(520,3),(544,8),(576,9),(640,0),(768,5),(1025,4),(1026,2),(1040,8),(1056,5),(1088,6),(1152,9),(1280,3),(1536,7),(2049,5),(2050,3),(2052,9),(2056,7),(2112,4),(2176,6),(2304,8),(2560,2),(3072,1)]
theorem ready0 : Ready s7_16 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨219673525124179901097989615073167034901130812481941220150094944105344853834212513061628138039622641017530209934802771490122459845997279443346612202673785102336,11⟩
def b1 : List Entry := [(69,1),(530,1),(168,1),(259,0),(1036,2),(2096,0),(448,4),(6,8),(9,6),(10,3),(17,9),(20,5),(24,4),(33,8),(34,7),(36,4),(66,5),(72,0),(80,7),(96,2),(129,5),(130,2),(132,0),(144,3),(260,3),(264,7),(272,2),(288,6),(513,4),(516,7),(520,5),(544,3),(576,6),(640,8),(768,9),(1025,7),(1026,6),(1040,8),(1056,5),(1088,3),(1152,9),(1280,1),(1536,0),(2049,3),(2050,9),(2052,6),(2056,10),(2112,8),(2176,7),(2304,5),(2560,2),(3072,4)]
theorem ready1 : Ready s7_16 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨487773210986878261957089783676748738561869643991248252213923897659829925125776261077499463860262425130182936230678650341489832927420860556845056,10⟩
def b2 : List Entry := [(69,0),(530,0),(168,0),(259,1),(1036,1),(2096,1),(448,2),(6,2),(9,2),(10,4),(17,7),(20,8),(24,6),(33,6),(34,5),(36,3),(66,6),(72,5),(80,4),(96,8),(129,3),(130,8),(132,7),(144,5),(260,4),(264,8),(272,3),(288,9),(513,4),(516,6),(520,3),(544,7),(576,1),(640,9),(768,5),(1025,5),(1026,9),(1040,2),(1056,4),(1088,3),(1152,6),(1280,7),(1536,8),(2049,8),(2050,3),(2052,5),(2056,7),(2112,9),(2176,4),(2304,6),(2560,2),(3072,0)]
theorem ready2 : Ready s7_16 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s7_16 ban w := by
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
theorem colour : Solves s7_16 := by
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
end EFL13M33Three.Seven.Case16

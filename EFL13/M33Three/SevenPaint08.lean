module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case8
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 44567655983747862663468763336
theorem blocked : conflict s7_8 ban = true := by decide +kernel
theorem sizes : (table s7_8).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨54918381281045682545653334739404808830048112213899216935313085264677163158695141625759827014388083879062446993428039353365390650892847784410925299566185219360,11⟩
def b0 : List Entry := [(73,1),(530,5),(1060,0),(2177,0),(262,1),(56,2),(448,2),(3,2),(5,5),(10,7),(12,8),(17,3),(20,7),(33,7),(34,3),(66,0),(68,4),(80,9),(96,10),(130,4),(132,6),(136,3),(144,1),(160,8),(257,4),(264,6),(272,0),(288,5),(513,8),(516,3),(520,0),(544,1),(576,6),(640,7),(768,9),(1025,9),(1026,8),(1032,4),(1040,6),(1088,7),(1152,5),(1280,3),(1536,2),(2050,9),(2052,2),(2056,5),(2064,8),(2080,6),(2112,3),(2304,7),(2560,4),(3072,1)]
theorem ready0 : Ready s7_8 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨439347050248359265645447144581142973126216574061061926896910206643100588107121163720157957801735966055020312725834312551338218003707026772304790503041878065520,11⟩
def b1 : List Entry := [(73,3),(530,0),(1060,0),(2177,0),(262,2),(56,1),(448,1),(3,7),(5,1),(10,6),(12,5),(17,2),(20,4),(33,4),(34,8),(66,4),(68,8),(80,9),(96,5),(130,10),(132,3),(136,4),(144,7),(160,6),(257,8),(264,0),(272,5),(288,7),(513,9),(516,7),(520,8),(544,2),(576,6),(640,5),(768,3),(1025,5),(1026,1),(1032,2),(1040,3),(1088,7),(1152,9),(1280,6),(1536,4),(2050,5),(2052,9),(2056,7),(2064,6),(2080,3),(2112,2),(2304,4),(2560,1),(3072,8)]
theorem ready1 : Ready s7_8 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨54918381281046511760112012425144530314606740120106679200965336510149570396059103232253916599715789882760140113295303880881363242118463670532677462353730799440,11⟩
def b2 : List Entry := [(73,1),(530,0),(1060,3),(2177,0),(262,1),(56,2),(448,2),(3,5),(5,7),(10,8),(12,0),(17,3),(20,4),(33,6),(34,4),(66,7),(68,6),(80,5),(96,8),(130,6),(132,8),(136,3),(144,1),(160,7),(257,8),(264,4),(272,6),(288,0),(513,2),(516,5),(520,7),(544,1),(576,3),(640,4),(768,9),(1025,4),(1026,2),(1032,9),(1040,7),(1088,0),(1152,5),(1280,10),(1536,6),(2050,3),(2052,2),(2056,6),(2064,9),(2080,5),(2112,4),(2304,7),(2560,8),(3072,1)]
theorem ready2 : Ready s7_8 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w3 : Ink := ⟨54918381281046341039488167017483566035252462578532286328467246489399272842763071243305150671086797599811389904623454077495435893590988806928083669703807404352,11⟩
def b3 : List Entry := [(73,1),(530,0),(1060,5),(2177,0),(262,1),(56,3),(448,2),(3,4),(5,9),(10,8),(12,0),(17,7),(20,2),(33,2),(34,6),(66,7),(68,8),(80,5),(96,0),(130,5),(132,3),(136,4),(144,1),(160,7),(257,8),(264,9),(272,6),(288,4),(513,6),(516,4),(520,5),(544,1),(576,9),(640,10),(768,3),(1025,3),(1026,2),(1032,7),(1040,4),(1088,6),(1152,9),(1280,0),(1536,8),(2050,3),(2052,6),(2056,2),(2064,8),(2080,9),(2112,4),(2304,5),(2560,7),(3072,1)]
theorem ready3 : Ready s7_8 ban w3 :=
  prepare b3 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2,w3]
theorem ready : ∀ w ∈ books, Ready s7_8 ban w := by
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
theorem colour : Solves s7_8 := by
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
end EFL13M33Three.Seven.Case8

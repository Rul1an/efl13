module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case9
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 40569772782029848455395381167208
theorem blocked : conflict s7_9 ban = true := by decide +kernel
theorem sizes : (table s7_9).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨439347050248360216803208568983544868375876371495789067340796196048964142439861234986777761084156141830212119203061913383808856817398006309371374137200096052880,11⟩
def b0 : List Entry := [(73,1),(146,1),(772,1),(1057,0),(2054,0),(56,2),(448,0),(3,9),(5,6),(10,6),(12,7),(17,8),(20,4),(34,4),(36,3),(66,10),(68,2),(80,9),(96,5),(129,2),(132,5),(136,8),(160,6),(257,7),(258,3),(264,5),(272,6),(288,8),(513,4),(514,5),(520,0),(528,7),(544,9),(576,8),(640,3),(1026,7),(1028,9),(1032,3),(1040,5),(1088,6),(1152,10),(1280,4),(1536,2),(2049,5),(2056,4),(2064,3),(2080,1),(2112,7),(2176,9),(2304,2),(2560,6),(3072,8)]
theorem ready0 : Ready s7_9 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨329510287686269754092342225232855604173356616534220475883311428582125705692401804689177188975975281204964042065513485498401880756950145935613442732390497911584,10⟩
def b1 : List Entry := [(73,1),(146,0),(772,0),(1057,0),(2054,1),(56,2),(448,2),(3,2),(5,3),(10,8),(12,5),(17,4),(20,6),(34,4),(36,7),(66,9),(68,8),(80,3),(96,5),(129,8),(132,4),(136,7),(160,6),(257,5),(258,3),(264,6),(272,7),(288,1),(513,7),(514,5),(520,4),(528,1),(544,9),(576,6),(640,3),(1026,7),(1028,2),(1032,3),(1040,5),(1088,4),(1152,1),(1280,9),(1536,8),(2049,9),(2056,0),(2064,8),(2080,3),(2112,7),(2176,5),(2304,4),(2560,2),(3072,6)]
theorem ready1 : Ready s7_9 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨54918381281046133735873497599062289345320297293489323162231337644487524163410782731187950946984638084315248066186904380135713527441388164505975091420547515488,11⟩
def b2 : List Entry := [(73,1),(146,1),(772,1),(1057,0),(2054,0),(56,2),(448,0),(3,6),(5,4),(10,7),(12,6),(17,8),(20,7),(34,3),(36,9),(66,4),(68,5),(80,6),(96,7),(129,5),(132,3),(136,8),(160,4),(257,10),(258,2),(264,5),(272,3),(288,6),(513,3),(514,8),(520,0),(528,4),(544,5),(576,2),(640,9),(1026,5),(1028,2),(1032,3),(1040,9),(1088,8),(1152,6),(1280,4),(1536,7),(2049,7),(2056,4),(2064,5),(2080,8),(2112,3),(2176,2),(2304,9),(2560,6),(3072,1)]
theorem ready2 : Ready s7_9 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s7_9 ban w := by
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
theorem colour : Solves s7_9 := by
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
end EFL13M33Three.Seven.Case9

module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case21
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 40579676905847792678912436076828
theorem blocked : conflict s7_21 ban = true := by decide +kernel
theorem sizes : (table s7_21).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨274591906405225864113239267263000610208409361994844247470031684596641226857210695696357676911682613459237239708960343060267838984443064065666596807290870825072,11⟩
def b0 : List Entry := [(21,1),(162,2),(265,2),(578,0),(1036,0),(112,3),(896,1),(3,7),(6,4),(10,5),(18,9),(24,6),(33,8),(36,5),(40,7),(65,4),(68,9),(72,1),(129,6),(132,7),(136,8),(144,0),(192,5),(258,8),(260,3),(272,4),(288,0),(320,6),(513,5),(516,6),(520,3),(528,2),(544,4),(1025,3),(1026,1),(1040,8),(1056,6),(1088,2),(1152,4),(1280,7),(1536,9),(2049,0),(2050,6),(2052,2),(2056,4),(2064,10),(2080,1),(2112,8),(2176,3),(2304,9),(2560,7),(3072,5)]
theorem ready0 : Ready s7_21 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨274591906405225669003954872510020311740931498278026657965663735919603388848024607162812326751235502748718132242721328732456728467793705275086548048556768362608,11⟩
def b1 : List Entry := [(21,2),(162,1),(265,1),(578,2),(1036,0),(112,3),(896,0),(3,7),(6,6),(10,5),(18,0),(24,4),(33,5),(36,8),(40,7),(65,4),(68,9),(72,6),(129,6),(132,4),(136,8),(144,5),(192,7),(258,8),(260,3),(272,6),(288,2),(320,5),(513,8),(516,1),(520,3),(528,7),(544,4),(1025,3),(1026,4),(1040,1),(1056,6),(1088,8),(1152,2),(1280,7),(1536,9),(2049,0),(2050,3),(2052,7),(2056,2),(2064,8),(2080,9),(2112,1),(2176,10),(2304,4),(2560,6),(3072,5)]
theorem ready1 : Ready s7_21 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨274591906405225193425074160311414680426467618426260517272391432917197020294148331356048158827408523542247922121291474369478059535505867563729926242444437880928,11⟩
def b2 : List Entry := [(21,1),(162,2),(265,2),(578,0),(1036,0),(112,3),(896,1),(3,6),(6,4),(10,7),(18,5),(24,4),(33,4),(36,6),(40,8),(65,5),(68,2),(72,1),(129,7),(132,9),(136,3),(144,0),(192,4),(258,10),(260,5),(272,8),(288,0),(320,6),(513,8),(516,3),(520,6),(528,7),(544,5),(1025,3),(1026,1),(1040,6),(1056,7),(1088,9),(1152,8),(1280,4),(1536,2),(2049,0),(2050,3),(2052,8),(2056,10),(2064,2),(2080,1),(2112,7),(2176,6),(2304,9),(2560,4),(3072,5)]
theorem ready2 : Ready s7_21 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w3 : Ink := ⟨384428668967314631812197431625203489163717625546396436569980602746111970744671960469568356877043012463978803370398694297782074481896191085577192071297813708896,11⟩
def b3 : List Entry := [(21,2),(162,2),(265,1),(578,1),(1036,0),(112,0),(896,3),(3,6),(6,8),(10,5),(18,7),(24,4),(33,4),(36,1),(40,3),(65,8),(68,3),(72,2),(129,7),(132,6),(136,8),(144,9),(192,4),(258,0),(260,7),(272,5),(288,9),(320,6),(513,5),(516,4),(520,9),(528,6),(544,7),(1025,3),(1026,4),(1040,1),(1056,6),(1088,9),(1152,5),(1280,2),(1536,8),(2049,0),(2050,3),(2052,9),(2056,6),(2064,10),(2080,8),(2112,5),(2176,1),(2304,4),(2560,2),(3072,7)]
theorem ready3 : Ready s7_21 ban w3 :=
  prepare b3 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2,w3]
theorem ready : ∀ w ∈ books, Ready s7_21 ban w := by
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
theorem colour : Solves s7_21 := by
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
end EFL13M33Three.Seven.Case21

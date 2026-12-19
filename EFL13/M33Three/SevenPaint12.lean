module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case12
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 2722258935372461281400594885226930454760
theorem blocked : conflict s7_12 ban = true := by decide +kernel
theorem sizes : (table s7_12).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨792631467853673549751262949714384324066527115878719870865337155001831941449719333883193615936338153828214605393677900361163249767621700142826304,11⟩
def b0 : List Entry := [(73,1),(530,0),(3076,0),(161,2),(262,1),(56,3),(448,0),(3,4),(5,3),(10,5),(12,8),(17,9),(20,4),(34,6),(36,5),(66,7),(68,10),(80,5),(96,4),(130,8),(132,7),(136,4),(144,1),(257,6),(264,9),(272,2),(288,7),(513,7),(516,9),(520,2),(544,8),(576,6),(640,5),(768,3),(1025,5),(1026,3),(1032,7),(1040,8),(1056,9),(1088,2),(1152,6),(1280,4),(1536,1),(2049,8),(2050,2),(2056,6),(2064,7),(2080,1),(2112,3),(2176,9),(2304,5),(2560,4)]
theorem ready0 : Ready s7_12 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨1182850036643170472094839531176474864842604690433666430142043780303529706738176333779272929281891451155717603125466238450568034147946254339081856,10⟩
def b1 : List Entry := [(73,2),(530,4),(3076,0),(161,1),(262,1),(56,0),(448,0),(3,8),(5,6),(10,7),(12,3),(17,3),(20,8),(34,3),(36,7),(66,9),(68,5),(80,1),(96,6),(130,6),(132,4),(136,5),(144,2),(257,7),(264,4),(272,5),(288,8),(513,0),(516,2),(520,8),(544,5),(576,7),(640,3),(768,9),(1025,5),(1026,2),(1032,9),(1040,6),(1056,4),(1088,8),(1152,7),(1280,3),(1536,1),(2049,4),(2050,5),(2056,1),(2064,7),(2080,9),(2112,3),(2176,8),(2304,2),(2560,6)]
theorem ready1 : Ready s7_12 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨1219433027467189677677539135245966959170063287344296670628821615222597671792624437181563877306398960085848049891348870158810319631759135752980544,11⟩
def b2 : List Entry := [(73,2),(530,0),(3076,0),(161,0),(262,1),(56,1),(448,4),(3,4),(5,8),(10,3),(12,4),(17,6),(20,5),(34,7),(36,6),(66,6),(68,3),(80,7),(96,5),(130,9),(132,7),(136,8),(144,10),(257,9),(264,0),(272,2),(288,10),(513,7),(516,2),(520,9),(544,3),(576,8),(640,1),(768,5),(1025,1),(1026,5),(1032,7),(1040,3),(1056,2),(1088,9),(1152,6),(1280,8),(1536,4),(2049,3),(2050,8),(2056,5),(2064,9),(2080,4),(2112,1),(2176,2),(2304,7),(2560,6)]
theorem ready2 : Ready s7_12 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s7_12 ban w := by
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
theorem colour : Solves s7_12 := by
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
end EFL13M33Three.Seven.Case12

module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short5K13
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 2723255856369298154842603213249745141790
theorem blocked : conflict s5_13 ban = true := by decide +kernel
theorem sizes : (table s5_13).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨5204171046972866409052865365769939132066232041742282053390535128775526462029420360132639694262556243971278209328213710113897185280,11⟩
def b0 : List Entry := [(7,1),(25,0),(98,0),(388,0),(3584,0),(10,7),(12,2),(18,5),(20,4),(33,8),(36,3),(40,6),(48,9),(65,6),(68,7),(72,8),(80,2),(129,2),(130,8),(136,5),(144,1),(160,7),(192,4),(257,4),(258,10),(264,9),(272,6),(288,1),(320,3),(513,7),(514,9),(516,8),(520,4),(528,3),(544,5),(576,1),(640,6),(768,2),(1025,10),(1026,2),(1028,6),(1032,3),(1040,7),(1056,4),(1088,5),(1152,9),(1280,8),(2049,9),(2050,4),(2052,5),(2056,1),(2064,8),(2080,2),(2112,10),(2176,3),(2304,7)]
theorem ready0 : Ready s5_13 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨1437780866775558533511879756386397631756694538710176989132244215147270777549223895628281211570961589050937319993355647643851685888,11⟩
def b1 : List Entry := [(7,1),(25,0),(98,0),(388,0),(3584,0),(10,10),(12,5),(18,3),(20,2),(33,4),(36,7),(40,2),(48,6),(65,2),(68,3),(72,8),(80,10),(129,6),(130,4),(136,3),(144,5),(160,1),(192,9),(257,9),(258,8),(264,6),(272,7),(288,5),(320,4),(513,5),(514,6),(516,9),(520,7),(528,4),(544,8),(576,1),(640,2),(768,3),(1025,7),(1026,2),(1028,4),(1032,9),(1040,8),(1056,3),(1088,5),(1152,10),(1280,1),(2049,3),(2050,5),(2052,8),(2056,4),(2064,1),(2080,9),(2112,6),(2176,7),(2304,2)]
theorem ready1 : Ready s5_13 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨3138207202623074043627359842304346335287936122669260500345415965238176760818153016731560101898624565970574065885713472824444715008,11⟩
def b2 : List Entry := [(7,1),(25,0),(98,0),(388,0),(3584,0),(10,4),(12,6),(18,9),(20,8),(33,4),(36,5),(40,1),(48,7),(65,3),(68,9),(72,7),(80,5),(129,7),(130,3),(136,8),(144,4),(160,2),(192,6),(257,5),(258,2),(264,9),(272,6),(288,3),(320,1),(513,10),(514,6),(516,4),(520,5),(528,3),(544,8),(576,2),(640,9),(768,7),(1025,6),(1026,7),(1028,3),(1032,2),(1040,1),(1056,9),(1088,4),(1152,5),(1280,8),(2049,9),(2050,5),(2052,7),(2056,3),(2064,2),(2080,6),(2112,8),(2176,1),(2304,4)]
theorem ready2 : Ready s5_13 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s5_13 ban w := by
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
theorem colour : Solves s5_13 := by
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
end EFL13M33Three.Seven.Short5K13

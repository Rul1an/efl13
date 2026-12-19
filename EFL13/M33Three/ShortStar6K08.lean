module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K8
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 2722258976006603317367478541540982439966
theorem blocked : conflict s6_8 ban = true := by decide +kernel
theorem sizes : (table s6_8).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨1195044366917845758216624312869397281382372393830643007762121648893355366363023489554224978709388700306675700311996394357417947105341455025045504,11⟩
def b0 : List Entry := [(7,1),(25,2),(42,0),(84,3),(896,0),(3200,1),(12,4),(18,7),(33,7),(36,6),(48,1),(65,5),(66,9),(72,10),(96,2),(129,3),(130,5),(132,7),(136,8),(144,4),(160,9),(192,6),(257,8),(258,4),(260,2),(264,9),(272,6),(288,5),(320,1),(513,4),(514,10),(516,5),(520,1),(528,8),(544,3),(576,7),(1025,6),(1026,8),(1028,9),(1032,7),(1040,5),(1056,4),(1088,0),(1280,3),(1536,2),(2049,9),(2050,2),(2052,0),(2056,3),(2064,10),(2080,8),(2112,4),(2304,7),(2560,6)]
theorem ready0 : Ready s6_8 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨426801559613516729032401278147393501500147562241294157125976500434996331370591371684783419414867008684393471466020240785215924130085092969152512,10⟩
def b1 : List Entry := [(7,0),(25,2),(42,3),(84,1),(896,1),(3200,0),(12,7),(18,8),(33,5),(36,2),(48,0),(65,3),(66,2),(72,4),(96,6),(129,4),(130,6),(132,5),(136,8),(144,3),(160,9),(192,7),(257,7),(258,4),(260,6),(264,0),(272,5),(288,8),(320,9),(513,8),(514,7),(516,9),(520,5),(528,6),(544,4),(576,0),(1025,6),(1026,5),(1028,4),(1032,9),(1040,7),(1056,1),(1088,8),(1280,2),(1536,3),(2049,1),(2050,9),(2052,8),(2056,6),(2064,4),(2080,7),(2112,5),(2304,3),(2560,2)]
theorem ready1 : Ready s6_8 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1]
theorem ready : ∀ w ∈ books, Ready s6_8 ban w := by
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
theorem colour : Solves s6_8 := by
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
end EFL13M33Three.Seven.Short6K8

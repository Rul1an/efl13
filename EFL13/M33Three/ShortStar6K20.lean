module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K20
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 2722259219321246390070751449219531456542
theorem blocked : conflict s6_20 ban = true := by decide +kernel
theorem sizes : (table s6_20).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨426801559613514562884202746269445730602610809151937869599824900062410168091875459846704315860029774299693444374893413246907149653433459336544256,10⟩
def b0 : List Entry := [(7,1),(25,2),(42,0),(196,0),(832,1),(3328,0),(12,8),(18,6),(20,4),(33,3),(36,6),(48,9),(65,8),(66,5),(72,7),(80,3),(96,4),(129,5),(130,2),(136,9),(144,1),(160,7),(257,9),(258,7),(260,2),(264,3),(272,5),(288,8),(384,6),(513,7),(514,8),(516,9),(520,6),(528,0),(544,5),(640,4),(1025,6),(1026,4),(1028,5),(1032,1),(1040,7),(1056,2),(1088,9),(1152,8),(1536,3),(2049,4),(2050,9),(2052,7),(2056,5),(2064,8),(2080,1),(2112,6),(2176,3),(2560,2)]
theorem ready0 : Ready s6_20 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨426801559613514562884202746275763422880316367431946813704249156077253815508931382190915553089823501346250376909407315829555431618811837432201216,11⟩
def b1 : List Entry := [(7,2),(25,0),(42,1),(196,0),(832,1),(3328,0),(12,3),(18,5),(20,1),(33,3),(36,10),(48,2),(65,4),(66,8),(72,5),(80,6),(96,7),(129,7),(130,3),(136,8),(144,9),(160,4),(257,8),(258,6),(260,5),(264,4),(272,3),(288,9),(384,2),(513,6),(514,9),(516,8),(520,7),(528,4),(544,0),(640,5),(1025,5),(1026,4),(1028,6),(1032,2),(1040,7),(1056,8),(1088,9),(1152,1),(1536,3),(2049,1),(2050,7),(2052,4),(2056,9),(2064,8),(2080,5),(2112,3),(2176,6),(2560,2)]
theorem ready1 : Ready s6_20 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1]
theorem ready : ∀ w ∈ books, Ready s6_20 ban w := by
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
theorem colour : Solves s6_20 := by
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
end EFL13M33Three.Seven.Short6K20

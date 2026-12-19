module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K13
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 332307028658603299894575600714825758
theorem blocked : conflict s6_13 ban = true := by decide +kernel
theorem sizes : (table s6_13).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨219673525124180096207274009822703157732942979647418706434194803720850285019072020862688267478503904068137740114896457271098547661569231176581364520932690886656,11⟩
def b0 : List Entry := [(7,2),(25,1),(42,0),(196,1),(336,4),(1664,0),(12,3),(18,5),(20,0),(33,3),(36,5),(48,2),(65,5),(66,3),(72,8),(96,6),(129,8),(130,7),(136,5),(144,6),(160,4),(257,0),(258,6),(260,8),(264,9),(288,7),(384,3),(513,4),(514,10),(516,7),(520,6),(528,8),(544,9),(576,2),(768,1),(1025,7),(1026,1),(1028,6),(1032,10),(1040,3),(1056,8),(1088,9),(1280,2),(2049,6),(2050,8),(2052,10),(2056,7),(2064,9),(2080,1),(2112,0),(2176,2),(2304,5),(2560,3),(3072,4)]
theorem ready0 : Ready s6_13 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨494265431529405265243687620784016731823027839945328586860730927300286512048847925389220308145541307316921794553327533186260358489489766780588290351117589544960,11⟩
def b1 : List Entry := [(7,2),(25,1),(42,0),(196,1),(336,0),(1664,0),(12,3),(18,4),(20,8),(33,4),(36,5),(48,9),(65,7),(66,6),(72,2),(96,8),(129,8),(130,7),(136,6),(144,5),(160,3),(257,3),(258,8),(260,6),(264,9),(288,7),(384,4),(513,6),(514,9),(516,4),(520,10),(528,3),(544,2),(576,5),(768,1),(1025,5),(1026,1),(1028,7),(1032,4),(1040,10),(1056,6),(1088,3),(1280,2),(2049,0),(2050,3),(2052,10),(2056,8),(2064,6),(2080,1),(2112,4),(2176,2),(2304,5),(2560,7),(3072,9)]
theorem ready1 : Ready s6_13 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨219673525124180486425842799323770967424464842064572356871809601689760811902317708911508312007418309330754296836880483798985332522515492812040153089511388086272,11⟩
def b2 : List Entry := [(7,2),(25,1),(42,0),(196,1),(336,3),(1664,0),(12,10),(18,9),(20,8),(33,4),(36,5),(48,2),(65,8),(66,10),(72,4),(96,6),(129,6),(130,8),(136,5),(144,7),(160,3),(257,0),(258,5),(260,6),(264,9),(288,7),(384,4),(513,3),(514,1),(516,9),(520,6),(528,4),(544,8),(576,7),(768,2),(1025,5),(1026,3),(1028,7),(1032,8),(1040,6),(1056,9),(1088,2),(1280,1),(2049,7),(2050,6),(2052,0),(2056,3),(2064,10),(2080,1),(2112,9),(2176,2),(2304,8),(2560,5),(3072,4)]
theorem ready2 : Ready s6_13 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s6_13 ban w := by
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
theorem colour : Solves s6_13 := by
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
end EFL13M33Three.Seven.Short6K13

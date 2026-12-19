module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case5
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 81134591988300153651539764135688
theorem blocked : conflict s7_5 ban = true := by decide +kernel
theorem sizes : (table s7_5).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨54918381281044902108515755741893915850869977902442282259913646109622233599070937474801348462371948548759434588376723312586192914723447045735197875822072629792,11⟩
def b0 : List Entry := [(521,1),(82,1),(164,1),(1281,0),(2054,3),(56,0),(448,2),(3,2),(5,10),(10,5),(12,2),(17,3),(20,6),(33,8),(34,7),(65,5),(68,0),(72,4),(96,3),(129,9),(130,0),(136,8),(144,10),(258,4),(260,7),(264,10),(272,5),(288,6),(514,8),(516,5),(528,9),(544,4),(576,7),(640,6),(768,3),(1026,6),(1028,8),(1032,3),(1040,4),(1056,5),(1088,9),(1152,7),(1536,2),(2049,4),(2056,9),(2064,7),(2080,2),(2112,6),(2176,5),(2304,8),(2560,0),(3072,1)]
theorem ready0 : Ready s7_5 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨54918381281045694739983609411790999714045270123973039191064607022507976793997483503515064864240785049470782549427538940541658812626252196621723555977556461104,10⟩
def b1 : List Entry := [(521,0),(82,2),(164,1),(1281,2),(2054,0),(56,3),(448,0),(3,3),(5,6),(10,1),(12,4),(17,1),(20,9),(33,7),(34,6),(65,5),(68,3),(72,8),(96,4),(129,4),(130,7),(136,2),(144,8),(258,5),(260,7),(264,6),(272,4),(288,9),(514,8),(516,2),(528,7),(544,5),(576,9),(640,6),(768,1),(1026,4),(1028,8),(1032,9),(1040,6),(1056,0),(1088,7),(1152,5),(1536,3),(2049,9),(2056,7),(2064,5),(2080,2),(2112,6),(2176,3),(2304,8),(2560,4),(3072,1)]
theorem ready1 : Ready s7_5 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨1195044366917842877239520265463352869833410805334608023512091250510132495076445097350245101690480121106801059459656804737369569275017219849783376,10⟩
def b2 : List Entry := [(521,0),(82,0),(164,0),(1281,1),(2054,4),(56,1),(448,2),(3,5),(5,8),(10,2),(12,9),(17,7),(20,6),(33,2),(34,3),(65,3),(68,1),(72,6),(96,4),(129,6),(130,8),(136,5),(144,3),(258,9),(260,7),(264,4),(272,5),(288,6),(514,1),(516,3),(528,4),(544,5),(576,9),(640,7),(768,8),(1026,6),(1028,5),(1032,3),(1040,9),(1056,8),(1088,7),(1152,4),(1536,2),(2049,9),(2056,8),(2064,2),(2080,7),(2112,5),(2176,1),(2304,3),(2560,6),(3072,0)]
theorem ready2 : Ready s7_5 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s7_5 ban w := by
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
theorem colour : Solves s7_5 := by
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
end EFL13M33Three.Seven.Case5

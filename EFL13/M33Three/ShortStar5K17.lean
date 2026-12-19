module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short5K17
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 2723255856369298154842603239631581757470
theorem blocked : conflict s5_17 ban = true := by decide +kernel
theorem sizes : (table s5_17).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨3181530166593711718090490049640005948549077377563526445458062386738153916948365419894856267925647312483348333849370661098302210048,11⟩
def b0 : List Entry := [(7,1),(25,0),(98,0),(392,2),(3584,0),(10,3),(12,9),(18,10),(20,7),(33,2),(36,4),(40,7),(48,3),(65,5),(68,6),(72,1),(80,2),(129,6),(130,7),(132,10),(144,9),(160,8),(192,4),(257,3),(258,5),(260,0),(272,1),(288,6),(320,8),(513,8),(514,2),(516,5),(520,6),(528,4),(544,10),(576,9),(640,3),(768,7),(1025,4),(1026,6),(1028,3),(1032,10),(1040,8),(1056,1),(1088,7),(1152,5),(1280,9),(2049,7),(2050,9),(2052,2),(2056,8),(2064,6),(2080,5),(2112,3),(2176,1),(2304,4)]
theorem ready0 : Ready s5_17 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨2518147280793324214523824683758881371511423256326701363606216114765665600786274699962576828116508802034571325285874887217101406208,11⟩
def b1 : List Entry := [(7,1),(25,3),(98,0),(392,1),(3584,0),(10,2),(12,0),(18,6),(20,7),(33,5),(36,2),(40,9),(48,8),(65,8),(68,3),(72,7),(80,2),(129,4),(130,8),(132,9),(144,0),(160,6),(192,5),(257,0),(258,5),(260,8),(272,9),(288,7),(320,4),(513,9),(514,7),(516,5),(520,8),(528,1),(544,4),(576,6),(640,3),(768,2),(1025,2),(1026,9),(1028,6),(1032,5),(1040,4),(1056,3),(1088,1),(1152,7),(1280,10),(2049,7),(2050,10),(2052,4),(2056,6),(2064,5),(2080,1),(2112,9),(2176,2),(2304,3)]
theorem ready1 : Ready s5_17 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨934151410616884777057568535677244577097805794782275622434574085318576698587031840796380695940021733403691843526437237739194679296,11⟩
def b2 : List Entry := [(7,1),(25,0),(98,0),(392,2),(3584,0),(10,3),(12,8),(18,5),(20,3),(33,7),(36,5),(40,9),(48,2),(65,2),(68,6),(72,4),(80,1),(129,5),(130,4),(132,0),(144,7),(160,1),(192,9),(257,4),(258,7),(260,10),(272,6),(288,8),(320,3),(513,3),(514,2),(516,7),(520,5),(528,8),(544,4),(576,10),(640,6),(768,9),(1025,10),(1026,6),(1028,4),(1032,1),(1040,9),(1056,3),(1088,7),(1152,8),(1280,5),(2049,8),(2050,9),(2052,2),(2056,7),(2064,4),(2080,6),(2112,5),(2176,3),(2304,1)]
theorem ready2 : Ready s5_17 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s5_17 ban w := by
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
theorem colour : Solves s5_17 := by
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
end EFL13M33Three.Seven.Short5K17

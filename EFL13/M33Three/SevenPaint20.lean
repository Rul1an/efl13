module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case20
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 4953577088375414729014968524
theorem blocked : conflict s7_20 ban = true := by decide +kernel
theorem sizes : (table s7_20).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨438995889888190284943312482535173513469461258437595951852690069722414165465841064676829608860769544456415809831172238761051980519735115938856976,11⟩
def b0 : List Entry := [(69,2),(530,0),(137,0),(1058,2),(268,1),(2096,1),(448,3),(3,1),(6,7),(10,8),(17,5),(20,6),(24,7),(33,8),(36,3),(40,4),(66,4),(72,5),(80,8),(96,0),(130,5),(132,4),(144,2),(160,6),(257,10),(258,6),(272,4),(288,7),(513,6),(516,9),(520,3),(544,5),(576,7),(640,1),(768,8),(1025,7),(1028,5),(1032,6),(1040,3),(1088,1),(1152,8),(1280,9),(1536,4),(2049,4),(2050,3),(2052,8),(2056,9),(2112,6),(2176,7),(2304,5),(2560,2),(3072,0)]
theorem ready0 : Ready s7_20 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨54918381281045658156992785397126205175613650534179198321686961680178236455180092697102201741584672109456628238949168980873565789209332811634527334515766263808,10⟩
def b1 : List Entry := [(69,2),(530,1),(137,4),(1058,2),(268,1),(2096,0),(448,0),(3,0),(6,9),(10,3),(17,5),(20,7),(24,2),(33,9),(36,4),(40,7),(66,5),(72,6),(80,4),(96,8),(130,6),(132,3),(144,8),(160,1),(257,7),(258,8),(272,6),(288,3),(513,3),(516,8),(520,5),(544,6),(576,9),(640,7),(768,2),(1025,8),(1028,6),(1032,9),(1040,3),(1088,7),(1152,5),(1280,4),(1536,0),(2049,6),(2050,7),(2052,5),(2056,8),(2112,3),(2176,2),(2304,9),(2560,4),(3072,1)]
theorem ready1 : Ready s7_20 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨54918381281046462982790913737711761272186742087354139177441786231560744668878441108343913557704895074832628154377523412522416845353779793031105036526368063600,10⟩
def b2 : List Entry := [(69,2),(530,1),(137,1),(1058,0),(268,0),(2096,2),(448,3),(3,7),(6,6),(10,4),(17,8),(20,7),(24,5),(33,5),(36,3),(40,6),(66,9),(72,8),(80,4),(96,7),(130,8),(132,5),(144,0),(160,9),(257,4),(258,2),(272,6),(288,1),(513,0),(516,9),(520,3),(544,4),(576,6),(640,7),(768,5),(1025,6),(1028,8),(1032,7),(1040,3),(1088,5),(1152,4),(1280,9),(1536,2),(2049,3),(2050,5),(2052,4),(2056,9),(2112,0),(2176,6),(2304,7),(2560,8),(3072,1)]
theorem ready2 : Ready s7_20 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s7_20 ban w := by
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
theorem colour : Solves s7_20 := by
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
end EFL13M33Three.Seven.Case20

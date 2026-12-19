module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K23
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 4954178230303820930116632606
theorem blocked : conflict s6_23 ban = true := by decide +kernel
theorem sizes : (table s6_23).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨439347050248359619281025110062398678622545445228237777724984315650167372552169563045917564087090533975575410979527360610425244403210370023427806094590033788928,11⟩
def b0 : List Entry := [(7,2),(25,1),(98,1),(388,0),(168,2),(592,0),(10,0),(12,3),(18,8),(20,5),(33,8),(36,4),(48,7),(65,4),(68,10),(72,8),(129,3),(130,5),(144,6),(192,7),(257,5),(258,6),(264,7),(272,4),(288,3),(320,9),(513,7),(514,9),(516,6),(520,4),(544,5),(640,10),(768,8),(1025,10),(1026,7),(1028,9),(1032,5),(1040,3),(1056,0),(1088,6),(1152,4),(1280,2),(1536,1),(2049,0),(2050,4),(2052,7),(2056,10),(2064,2),(2080,6),(2112,5),(2176,9),(2304,1),(2560,3),(3072,8)]
theorem ready0 : Ready s6_23 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨274591906405224791012175096139133107563403980832154593038427748944396613978807171269335362006334317056855119727304761930742772929933677477846942316592894050304,11⟩
def b1 : List Entry := [(7,1),(25,2),(98,2),(388,0),(168,1),(592,0),(10,8),(12,3),(18,4),(20,5),(33,0),(36,4),(48,3),(65,3),(68,6),(72,5),(129,6),(130,5),(144,7),(192,8),(257,4),(258,6),(264,10),(272,1),(288,5),(320,9),(513,5),(514,3),(516,9),(520,6),(544,7),(640,4),(768,8),(1025,8),(1026,7),(1028,10),(1032,0),(1040,6),(1056,9),(1088,4),(1152,2),(1280,3),(1536,1),(2049,9),(2050,0),(2052,8),(2056,4),(2064,10),(2080,6),(2112,1),(2176,3),(2304,7),(2560,2),(3072,5)]
theorem ready1 : Ready s6_23 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨384428668967314412314252487530591723816116686585135562354793381236537139243797047710206425161197039242498078367962093048180118352926697643660659353961048834048,11⟩
def b2 : List Entry := [(7,2),(25,1),(98,1),(388,0),(168,2),(592,0),(10,9),(12,4),(18,7),(20,6),(33,4),(36,7),(48,5),(65,8),(68,3),(72,6),(129,6),(130,5),(144,8),(192,7),(257,7),(258,3),(264,5),(272,4),(288,6),(320,9),(513,5),(514,4),(516,10),(520,7),(544,3),(640,9),(768,8),(1025,9),(1026,8),(1028,5),(1032,0),(1040,2),(1056,10),(1088,4),(1152,3),(1280,1),(1536,6),(2049,0),(2050,6),(2052,8),(2056,10),(2064,3),(2080,9),(2112,5),(2176,4),(2304,2),(2560,1),(3072,7)]
theorem ready2 : Ready s6_23 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w3 : Ink := ⟨274591906405225266591055808337524831743262843008982054098247525976012994144485055976249500225625569744323232614715256557836777992318120698558394156721331240960,12⟩
def b3 : List Entry := [(7,2),(25,1),(98,1),(388,0),(168,2),(592,0),(10,8),(12,4),(18,9),(20,5),(33,0),(36,6),(48,4),(65,5),(68,8),(72,7),(129,10),(130,3),(144,7),(192,6),(257,8),(258,5),(264,3),(272,6),(288,7),(320,4),(513,6),(514,10),(516,7),(520,5),(544,3),(640,1),(768,9),(1025,9),(1026,6),(1028,10),(1032,0),(1040,3),(1056,11),(1088,2),(1152,4),(1280,1),(1536,8),(2049,7),(2050,0),(2052,1),(2056,6),(2064,10),(2080,8),(2112,3),(2176,9),(2304,2),(2560,4),(3072,5)]
theorem ready3 : Ready s6_23 ban w3 :=
  prepare b3 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2,w3]
theorem ready : ∀ w ∈ books, Ready s6_23 ban w := by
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
theorem colour : Solves s6_23 := by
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
end EFL13M33Three.Seven.Short6K23

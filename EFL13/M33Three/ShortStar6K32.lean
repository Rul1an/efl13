module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K32
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 996921051308050477909022249517989918
theorem blocked : conflict s6_32 ban = true := by decide +kernel
theorem sizes : (table s6_32).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨109836762562089755439710412787666100697958886526156197038098139265808872512545235282489688132071533144252096754125223433169868364039772921420650474153114075136,11⟩
def b0 : List Entry := [(7,0),(25,1),(98,3),(392,0),(1568,0),(2688,1),(10,7),(12,4),(18,6),(20,3),(33,10),(36,2),(40,6),(48,5),(65,9),(68,8),(72,2),(80,7),(129,2),(130,9),(132,10),(144,8),(160,4),(192,6),(257,4),(258,5),(260,7),(272,2),(288,8),(320,1),(513,5),(514,2),(516,6),(520,3),(528,10),(576,4),(768,9),(1025,7),(1026,8),(1028,1),(1032,9),(1040,4),(1088,5),(1152,3),(1280,6),(2049,6),(2050,4),(2052,5),(2056,8),(2064,9),(2080,7),(2112,0),(2304,3),(3072,2)]
theorem ready0 : Ready s6_32 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨329510287686269266319131238357474624187620347648003612174189676667599718835724338840357025659248410668981276613189363451825017870378217868300122225821444210688,10⟩
def b1 : List Entry := [(7,0),(25,2),(98,2),(392,1),(1568,1),(2688,0),(10,5),(12,4),(18,7),(20,9),(33,4),(36,3),(40,6),(48,0),(65,6),(68,8),(72,3),(80,1),(129,3),(130,6),(132,5),(144,4),(160,7),(192,9),(257,7),(258,8),(260,6),(272,5),(288,9),(320,0),(513,5),(514,4),(516,2),(520,8),(528,6),(576,7),(768,3),(1025,8),(1026,9),(1028,7),(1032,0),(1040,3),(1088,5),(1152,2),(1280,4),(2049,9),(2050,3),(2052,1),(2056,7),(2064,8),(2080,5),(2112,4),(2304,2),(3072,6)]
theorem ready1 : Ready s6_32 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨54918381281044877719855206397765963171938900734154058404933967340810383463026286780941228233355815773058607479392073778464242136738030611520547186149172445184,10⟩
def b2 : List Entry := [(7,2),(25,1),(98,1),(392,0),(1568,0),(2688,2),(10,6),(12,3),(18,7),(20,0),(33,7),(36,9),(40,2),(48,8),(65,8),(68,6),(72,7),(80,5),(129,5),(130,3),(132,1),(144,4),(160,6),(192,9),(257,9),(258,5),(260,8),(272,2),(288,3),(320,4),(513,6),(514,4),(516,7),(520,5),(528,9),(576,3),(768,1),(1025,4),(1026,8),(1028,5),(1032,9),(1040,3),(1088,2),(1152,7),(1280,6),(2049,3),(2050,9),(2052,4),(2056,8),(2064,6),(2080,5),(2112,0),(2304,7),(3072,1)]
theorem ready2 : Ready s6_32 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s6_32 ban w := by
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
theorem colour : Solves s6_32 := by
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
end EFL13M33Three.Seven.Short6K32

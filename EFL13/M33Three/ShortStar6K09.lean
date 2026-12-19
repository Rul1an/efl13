module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K9
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 4953573988682876106691493918
theorem blocked : conflict s6_9 ban = true := by decide +kernel
theorem sizes : (table s6_9).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨268275266042785591602065116945980269678932174891550180061525696035655852888433736820831320972310765093467270214862751249090775852087939398893568,11⟩
def b0 : List Entry := [(7,2),(25,0),(42,1),(196,0),(336,1),(416,2),(12,3),(18,6),(20,8),(33,4),(36,7),(48,10),(65,6),(66,4),(72,7),(96,3),(129,1),(130,3),(136,6),(144,5),(257,5),(258,0),(260,4),(264,8),(513,3),(514,9),(516,5),(520,2),(528,4),(544,0),(576,8),(640,7),(768,10),(1025,8),(1026,7),(1028,1),(1032,5),(1040,2),(1056,9),(1088,10),(1152,4),(1280,3),(1536,6),(2049,10),(2050,8),(2052,6),(2056,4),(2064,3),(2080,5),(2112,2),(2176,9),(2304,7),(2560,1),(3072,0)]
theorem ready0 : Ready s6_9 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨1390153651312594154403966647670606092227102503984691510613745856844260084421449247636515634225646716815701672641072292362142890841336156000354304,11⟩
def b1 : List Entry := [(7,2),(25,1),(42,0),(196,0),(336,2),(416,1),(12,6),(18,4),(20,3),(33,8),(36,7),(48,5),(65,3),(66,7),(72,5),(96,6),(129,7),(130,3),(136,2),(144,9),(257,6),(258,10),(260,4),(264,8),(513,0),(514,8),(516,1),(520,9),(528,6),(544,4),(576,10),(640,5),(768,3),(1025,5),(1026,1),(1028,8),(1032,7),(1040,10),(1056,3),(1088,4),(1152,6),(1280,9),(1536,2),(2049,4),(2050,6),(2052,9),(2056,3),(2064,8),(2080,2),(2112,1),(2176,10),(2304,5),(2560,7),(3072,0)]
theorem ready1 : Ready s6_9 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨384428668967314217204968092786961062510552054260860326116007912789681875090689306966342982960666764730765068244646919572783163788175675938010814401738571776000,11⟩
def b2 : List Entry := [(7,1),(25,2),(42,0),(196,0),(336,1),(416,2),(12,7),(18,4),(20,5),(33,3),(36,8),(48,7),(65,7),(66,5),(72,6),(96,4),(129,5),(130,3),(136,8),(144,6),(257,4),(258,7),(260,6),(264,3),(513,10),(514,2),(516,4),(520,1),(528,3),(544,9),(576,8),(640,7),(768,5),(1025,0),(1026,10),(1028,3),(1032,5),(1040,8),(1056,1),(1088,2),(1152,4),(1280,9),(1536,6),(2049,8),(2050,6),(2052,2),(2056,4),(2064,9),(2080,5),(2112,3),(2176,1),(2304,10),(2560,0),(3072,7)]
theorem ready2 : Ready s6_9 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s6_9 ban w := by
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
theorem colour : Solves s6_9 := by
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
end EFL13M33Three.Seven.Short6K9

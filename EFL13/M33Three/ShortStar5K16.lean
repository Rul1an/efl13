module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short5K16
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 332307003897990970041907723412848670
theorem blocked : conflict s5_16 ban = true := by decide +kernel
theorem sizes : (table s5_16).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨439347050248360192414548019640074883212249353615207240132073314867959147798647024990077546248098763135333140272572681748059019040075958281264691657758449074176,11⟩
def b0 : List Entry := [(7,2),(25,1),(98,1),(392,0),(1568,0),(10,7),(12,6),(18,8),(20,4),(33,4),(36,10),(40,3),(48,9),(65,9),(68,0),(72,8),(80,6),(129,8),(130,5),(132,3),(144,2),(160,6),(192,7),(257,7),(258,6),(260,8),(272,3),(288,5),(320,4),(513,10),(514,3),(516,5),(520,4),(528,7),(576,2),(640,9),(768,1),(1025,6),(1026,4),(1028,7),(1032,2),(1040,5),(1088,3),(1152,1),(1280,9),(2049,3),(2050,10),(2052,1),(2056,9),(2064,0),(2080,7),(2112,5),(2176,4),(2304,2),(2560,6),(3072,8)]
theorem ready0 : Ready s5_16 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨384428668967314924476124023747679985868924636771555563491460116930957319733279404066138168193169769534151017512965912353707281135137960574702656947552023216128,11⟩
def b1 : List Entry := [(7,2),(25,1),(98,1),(392,0),(1568,0),(10,8),(12,6),(18,0),(20,3),(33,6),(36,10),(40,7),(48,4),(65,9),(68,0),(72,4),(80,8),(129,3),(130,4),(132,5),(144,10),(160,8),(192,7),(257,5),(258,7),(260,4),(272,6),(288,2),(320,3),(513,8),(514,3),(516,1),(520,5),(528,7),(576,2),(640,6),(768,9),(1025,4),(1026,6),(1028,9),(1032,3),(1040,2),(1088,5),(1152,1),(1280,8),(2049,0),(2050,10),(2052,8),(2056,2),(2064,5),(2080,3),(2112,6),(2176,9),(2304,1),(2560,4),(3072,7)]
theorem ready1 : Ready s5_16 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨219673525124179705988705220324516325145468543840243987066858247508817966278621974684192673240162214233422370932720530674847558291442377806496706061525798879232,11⟩
def b2 : List Entry := [(7,3),(25,1),(98,1),(392,0),(1568,0),(10,10),(12,5),(18,9),(20,0),(33,5),(36,2),(40,6),(48,8),(65,9),(68,4),(72,8),(80,6),(129,2),(130,6),(132,7),(144,4),(160,10),(192,5),(257,4),(258,2),(260,1),(272,3),(288,9),(320,7),(513,6),(514,5),(516,9),(520,4),(528,7),(576,2),(640,3),(768,8),(1025,7),(1026,8),(1028,6),(1032,9),(1040,2),(1088,3),(1152,1),(1280,5),(2049,10),(2050,7),(2052,8),(2056,2),(2064,5),(2080,3),(2112,0),(2176,9),(2304,6),(2560,1),(3072,4)]
theorem ready2 : Ready s5_16 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s5_16 ban w := by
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
theorem colour : Solves s5_16 := by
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
end EFL13M33Three.Seven.Short5K16

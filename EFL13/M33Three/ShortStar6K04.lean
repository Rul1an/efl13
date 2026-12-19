module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K4
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 14858303228713475339142217758
theorem blocked : conflict s6_4 ban = true := by decide +kernel
theorem sizes : (table s6_4).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨384428668967315022030766221124863302526193763821866410518774160370199326589890119852737043147310249414276060464763104876214249875760493254772028192686077902848,11⟩
def b0 : List Entry := [(7,0),(25,2),(42,3),(84,1),(416,1),(704,0),(12,4),(18,5),(33,4),(36,6),(48,0),(65,8),(66,9),(72,5),(96,7),(129,7),(130,4),(132,5),(136,8),(144,6),(257,3),(258,2),(260,8),(264,7),(272,4),(320,10),(513,6),(514,10),(516,3),(520,1),(528,7),(544,2),(768,9),(1025,5),(1026,1),(1028,2),(1032,6),(1040,10),(1056,9),(1088,4),(1152,3),(1280,0),(1536,8),(2049,1),(2050,8),(2052,9),(2056,0),(2064,3),(2080,10),(2112,6),(2176,2),(2304,5),(2560,4),(3072,7)]
theorem ready0 : Ready s6_4 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨439347050248360436301153513078010418720076399703382374878070277257304752814169865008305565961410170747474306895738191272176295441147511041884351062237673160704,11⟩
def b1 : List Entry := [(7,1),(25,2),(42,3),(84,0),(416,0),(704,1),(12,4),(18,4),(33,8),(36,7),(48,1),(65,6),(66,7),(72,5),(96,4),(129,4),(130,2),(132,9),(136,6),(144,8),(257,9),(258,5),(260,8),(264,7),(272,6),(320,3),(513,10),(514,0),(516,6),(520,8),(528,3),(544,5),(768,2),(1025,3),(1026,6),(1028,2),(1032,0),(1040,7),(1056,9),(1088,10),(1152,5),(1280,1),(1536,4),(2049,0),(2050,9),(2052,10),(2056,1),(2064,5),(2080,6),(2112,2),(2176,3),(2304,4),(2560,7),(3072,8)]
theorem ready1 : Ready s6_4 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨1195044366917847079567025417325615792255045386675690713296003603392643444341317247008257717194834762232236672976812969950109845247829313636532224,11⟩
def b2 : List Entry := [(7,0),(25,1),(42,2),(84,2),(416,0),(704,1),(12,3),(18,4),(33,7),(36,8),(48,6),(65,9),(66,3),(72,8),(96,5),(129,8),(130,7),(132,4),(136,6),(144,5),(257,2),(258,5),(260,7),(264,4),(272,3),(320,6),(513,3),(514,10),(516,5),(520,0),(528,9),(544,4),(768,8),(1025,5),(1026,9),(1028,6),(1032,7),(1040,8),(1056,10),(1088,4),(1152,3),(1280,1),(1536,2),(2049,4),(2050,8),(2052,1),(2056,5),(2064,7),(2080,3),(2112,10),(2176,2),(2304,9),(2560,6),(3072,0)]
theorem ready2 : Ready s6_4 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s6_4 ban w := by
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
theorem colour : Solves s6_4 := by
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
end EFL13M33Three.Seven.Short6K4

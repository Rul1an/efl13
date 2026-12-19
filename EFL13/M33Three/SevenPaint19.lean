module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case19
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 4953576497971579564784812364
theorem blocked : conflict s7_19 ban = true := by decide +kernel
theorem sizes : (table s7_19).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨54918381281045304521414819910395560107495472469137942560999077362200254088570716148010259119937271318470220147675409721838539172610526524298191258574620262400,11⟩
def b0 : List Entry := [(69,2),(146,2),(265,1),(546,1),(1036,0),(2096,0),(448,0),(3,0),(6,7),(10,8),(17,5),(20,4),(24,7),(33,6),(36,5),(40,9),(66,4),(72,3),(80,1),(96,7),(129,3),(132,1),(136,6),(160,4),(258,5),(260,3),(272,6),(288,8),(513,8),(516,9),(520,4),(528,10),(576,6),(640,5),(768,7),(1025,4),(1026,6),(1040,8),(1056,2),(1088,5),(1152,7),(1280,9),(1536,3),(2049,7),(2050,3),(2052,6),(2056,5),(2112,9),(2176,8),(2304,4),(2560,2),(3072,1)]
theorem ready0 : Ready s7_19 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨402412899064177214975385220014848635960101081161452421772715220789217578086006225487476859513249525229369127224811708221123626104263735043752032,11⟩
def b1 : List Entry := [(69,2),(146,2),(265,1),(546,0),(1036,3),(2096,1),(448,0),(3,6),(6,1),(10,7),(17,5),(20,8),(24,0),(33,10),(36,9),(40,2),(66,9),(72,4),(80,6),(96,8),(129,3),(132,7),(136,6),(160,4),(258,4),(260,5),(272,3),(288,7),(513,9),(516,4),(520,5),(528,7),(576,3),(640,8),(768,6),(1025,7),(1026,8),(1040,4),(1056,6),(1088,5),(1152,9),(1280,2),(1536,1),(2049,4),(2050,3),(2052,6),(2056,8),(2112,7),(2176,5),(2304,9),(2560,2),(3072,0)]
theorem ready1 : Ready s7_19 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨54918381281045341104405643926395243473272355032162937415920904574889054830612076827148524840439002459927024450690668436255006426868178562680644945215968575616,10⟩
def b2 : List Entry := [(69,1),(146,2),(265,2),(546,1),(1036,3),(2096,0),(448,0),(3,8),(6,5),(10,0),(17,5),(20,4),(24,8),(33,4),(36,2),(40,6),(66,4),(72,5),(80,6),(96,3),(129,3),(132,6),(136,1),(160,7),(258,6),(260,7),(272,1),(288,8),(513,9),(516,0),(520,4),(528,7),(576,8),(640,5),(768,3),(1025,0),(1026,7),(1040,9),(1056,5),(1088,2),(1152,8),(1280,4),(1536,6),(2049,6),(2050,3),(2052,8),(2056,7),(2112,9),(2176,4),(2304,5),(2560,2),(3072,1)]
theorem ready2 : Ready s7_19 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s7_19 ban w := by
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
theorem colour : Solves s7_19 := by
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
end EFL13M33Three.Seven.Case19

module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case15
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 4953576497971599355992932678
theorem blocked : conflict s7_15 ban = true := by decide +kernel
theorem sizes : (table s7_15).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨384428668967314546451885508919715903652163612624275340748144686144229895263589943643408681004342969369778777137071676820547227680404170567578428540349402222592,11⟩
def b0 : List Entry := [(69,0),(146,0),(552,0),(259,1),(1036,2),(2096,1),(448,2),(6,8),(9,9),(10,5),(17,2),(20,5),(24,4),(33,3),(34,2),(36,7),(66,3),(72,1),(80,7),(96,6),(129,7),(132,1),(136,6),(160,4),(260,4),(264,3),(272,8),(288,5),(513,4),(514,7),(516,6),(528,3),(576,8),(640,5),(768,9),(1025,5),(1026,9),(1040,10),(1056,8),(1088,4),(1152,3),(1280,6),(1536,1),(2049,6),(2050,4),(2052,3),(2056,8),(2112,5),(2176,9),(2304,0),(2560,2),(3072,7)]
theorem ready0 : Ready s7_15 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨219673525124179535268081374915311980274660289355541721576968804664807673431045225840574286344010775689998058979690805773979286925741909240576625529970708848640,11⟩
def b1 : List Entry := [(69,1),(146,1),(552,1),(259,0),(1036,0),(2096,2),(448,2),(6,2),(9,2),(10,5),(17,6),(20,8),(24,4),(33,7),(34,3),(36,6),(66,4),(72,3),(80,0),(96,8),(129,8),(132,4),(136,7),(160,0),(260,5),(264,6),(272,3),(288,4),(513,4),(514,6),(516,3),(528,7),(576,9),(640,5),(768,8),(1025,5),(1026,8),(1040,9),(1056,10),(1088,6),(1152,3),(1280,7),(1536,2),(2049,3),(2050,9),(2052,7),(2056,8),(2112,5),(2176,6),(2304,1),(2560,0),(3072,4)]
theorem ready1 : Ready s7_15 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨54918381281044902108515755739516568202981241593479529359605325401162619639328611821698317698377093700702391205739428854217218418649291561869772378148984340480,10⟩
def b2 : List Entry := [(69,1),(146,1),(552,1),(259,2),(1036,0),(2096,3),(448,0),(6,5),(9,4),(10,8),(17,0),(20,4),(24,7),(33,9),(34,0),(36,2),(66,3),(72,9),(80,2),(96,7),(129,5),(132,8),(136,6),(160,4),(260,7),(264,3),(272,8),(288,6),(513,6),(514,4),(516,3),(528,9),(576,8),(640,7),(768,5),(1025,7),(1026,6),(1040,5),(1056,8),(1088,4),(1152,3),(1280,9),(1536,2),(2049,8),(2050,7),(2052,6),(2056,2),(2112,5),(2176,9),(2304,4),(2560,0),(3072,1)]
theorem ready2 : Ready s7_15 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s7_15 ban w := by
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
theorem colour : Solves s7_15 := by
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
end EFL13M33Three.Seven.Case15

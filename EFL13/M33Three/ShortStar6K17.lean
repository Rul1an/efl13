module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K17
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 2722258975932342026583299066297202163742
theorem blocked : conflict s6_17 ban = true := by decide +kernel
theorem sizes : (table s6_17).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨292663926592126741100971066659104595621972169981183905675166394783469547351326057990342688928445658123665086334779783465843402811021682146279424,10⟩
def b0 : List Entry := [(7,3),(25,1),(42,0),(196,1),(784,0),(3136,0),(12,7),(18,2),(20,6),(33,6),(36,4),(48,3),(65,2),(66,7),(72,8),(80,5),(96,9),(129,0),(130,8),(136,4),(144,9),(160,5),(257,5),(258,6),(260,8),(264,2),(288,1),(320,4),(384,7),(513,4),(514,5),(516,9),(520,3),(544,7),(576,6),(640,2),(1025,7),(1026,1),(1028,5),(1032,6),(1040,4),(1056,2),(1152,3),(1280,9),(1536,8),(2049,9),(2050,4),(2052,2),(2056,5),(2064,7),(2080,8),(2176,6),(2304,3),(2560,1)]
theorem ready0 : Ready s6_17 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨597522183458926236638019880864371139117957714833490818670894652168613012213744899561832460466224515913518265087164114230440286129258457822396416,11⟩
def b1 : List Entry := [(7,3),(25,1),(42,2),(196,1),(784,0),(3136,0),(12,0),(18,4),(20,5),(33,7),(36,4),(48,8),(65,9),(66,5),(72,8),(80,6),(96,3),(129,8),(130,7),(136,6),(144,9),(160,0),(257,2),(258,9),(260,6),(264,3),(288,1),(320,4),(384,5),(513,5),(514,6),(516,8),(520,7),(544,9),(576,2),(640,4),(1025,6),(1026,8),(1028,9),(1032,4),(1040,2),(1056,5),(1152,3),(1280,7),(1536,1),(2049,4),(2050,1),(2052,7),(2056,5),(2064,10),(2080,6),(2176,2),(2304,8),(2560,3)]
theorem ready1 : Ready s6_17 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1]
theorem ready : ∀ w ∈ books, Ready s6_17 ban w := by
  intro w hw
  simp only [books,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact ready0
  · exact ready1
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
theorem colour : Solves s6_17 := by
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
end EFL13M33Three.Seven.Short6K17

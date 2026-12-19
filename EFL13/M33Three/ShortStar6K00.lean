module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K0
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 332307003907056069023593082071990302
theorem blocked : conflict s6_0 ban = true := by decide +kernel
theorem sizes : (table s6_0).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨439347050248360387523832414390986510150129272796630539783712771871814471197743775917024762508187402352176074278801320308804596151301857127454799112499172999168,11⟩
def b0 : List Entry := [(7,0),(25,1),(42,3),(52,2),(448,1),(1600,0),(12,4),(18,9),(33,8),(65,6),(66,8),(68,5),(72,7),(80,4),(96,9),(129,5),(130,4),(132,8),(136,9),(144,6),(160,7),(257,10),(258,2),(260,7),(264,0),(272,3),(288,6),(513,2),(514,10),(516,1),(520,6),(528,8),(544,4),(640,3),(768,5),(1025,4),(1026,6),(1028,3),(1032,5),(1040,7),(1056,1),(1152,2),(1280,9),(2049,9),(2050,1),(2052,6),(2056,2),(2064,5),(2080,10),(2112,3),(2176,0),(2304,4),(2560,7),(3072,8)]
theorem ready0 : Ready s6_0 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨439347050248359802195979230145773578955891474898789508855419122596034524035824287055518575439370500263148766286343618020353684324317787879671979152364009422848,11⟩
def b1 : List Entry := [(7,1),(25,2),(42,3),(52,0),(448,1),(1600,0),(12,4),(18,5),(33,4),(65,7),(66,6),(68,3),(72,8),(80,4),(96,5),(129,8),(130,2),(132,9),(136,0),(144,3),(160,6),(257,0),(258,4),(260,10),(264,5),(272,7),(288,8),(513,6),(514,8),(516,5),(520,9),(528,1),(544,2),(640,7),(768,3),(1025,5),(1026,7),(1028,2),(1032,1),(1040,9),(1056,10),(1152,4),(1280,6),(2049,3),(2050,0),(2052,7),(2056,6),(2064,10),(2080,1),(2112,2),(2176,5),(2304,9),(2560,4),(3072,8)]
theorem ready1 : Ready s6_0 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨54918381281046438594130364392368057916829648225259805307072448865770601794155414145036103653921130356203658457065617470496705681997451291249122607960197955584,11⟩
def b2 : List Entry := [(7,2),(25,3),(42,1),(52,0),(448,1),(1600,0),(12,5),(18,4),(33,6),(65,5),(66,3),(68,7),(72,6),(80,8),(96,2),(129,9),(130,7),(132,4),(136,0),(144,5),(160,8),(257,8),(258,0),(260,9),(264,7),(272,6),(288,4),(513,7),(514,5),(516,3),(520,4),(528,1),(544,9),(640,6),(768,2),(1025,4),(1026,9),(1028,6),(1032,8),(1040,7),(1056,5),(1152,2),(1280,3),(2049,0),(2050,6),(2052,10),(2056,9),(2064,2),(2080,7),(2112,4),(2176,3),(2304,5),(2560,8),(3072,1)]
theorem ready2 : Ready s6_0 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s6_0 ban w := by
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
theorem colour : Solves s6_0 := by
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
end EFL13M33Three.Seven.Short6K0

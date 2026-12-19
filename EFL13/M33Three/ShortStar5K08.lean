module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short5K8
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 332307003907056069014585882011942942
theorem blocked : conflict s5_8 ban = true := by decide +kernel
theorem sizes : (table s5_8).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨494265431529404094587981252283469541976911993904342464491709259904107174670569909832097983805798227178286168445620292820329218815762788673575726752172640043008,11⟩
def b0 : List Entry := [(7,1),(25,0),(42,2),(448,1),(1600,0),(12,5),(18,3),(20,10),(33,3),(36,0),(48,1),(65,2),(66,4),(68,3),(72,6),(80,8),(96,9),(129,4),(130,0),(132,6),(136,9),(144,5),(160,7),(257,7),(258,5),(260,8),(264,4),(272,9),(288,6),(513,8),(514,9),(516,4),(520,7),(528,6),(544,5),(640,2),(768,3),(1025,5),(1026,10),(1028,7),(1032,1),(1040,4),(1056,8),(1152,3),(1280,2),(2049,10),(2050,6),(2052,2),(2056,3),(2064,7),(2080,4),(2112,5),(2176,8),(2304,0),(2560,1),(3072,9)]
theorem ready0 : Ready s5_8 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨274591906405225949473551189959466188473078087112544866848206574004203924178254135331031231663046364406692153928933018363145410655860209503789773075778599124992,11⟩
def b1 : List Entry := [(7,2),(25,1),(42,0),(448,1),(1600,0),(12,8),(18,3),(20,0),(33,7),(36,10),(48,2),(65,4),(66,5),(68,6),(72,7),(80,8),(96,3),(129,0),(130,4),(132,5),(136,6),(144,9),(160,8),(257,8),(258,7),(260,4),(264,9),(272,5),(288,6),(513,5),(514,6),(516,1),(520,4),(528,7),(544,9),(640,2),(768,3),(1025,6),(1026,8),(1028,3),(1032,10),(1040,4),(1056,1),(1152,7),(1280,2),(2049,9),(2050,1),(2052,7),(2056,2),(2064,6),(2080,4),(2112,10),(2176,3),(2304,0),(2560,8),(3072,5)]
theorem ready1 : Ready s5_8 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨1170655706368498624733319918822155454192783400874360660005101216403329455175461948549806868176442402300686876136531301751453856641440586336829440,11⟩
def b2 : List Entry := [(7,2),(25,0),(42,1),(448,0),(1600,1),(12,6),(18,3),(20,8),(33,10),(36,0),(48,2),(65,3),(66,4),(68,5),(72,8),(80,6),(96,7),(129,1),(130,6),(132,3),(136,10),(144,9),(160,5),(257,6),(258,9),(260,1),(264,5),(272,7),(288,4),(513,5),(514,0),(516,9),(520,2),(528,4),(544,3),(640,7),(768,8),(1025,7),(1026,8),(1028,4),(1032,9),(1040,5),(1056,6),(1152,2),(1280,3),(2049,9),(2050,5),(2052,7),(2056,3),(2064,1),(2080,8),(2112,10),(2176,4),(2304,2),(2560,6),(3072,0)]
theorem ready2 : Ready s5_8 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w3 : Ink := ⟨390218568789499816859106869706730649293379606165632736192649272212209459580091258520640064012920843446127868272699659151043713870022110213046272,11⟩
def b3 : List Entry := [(7,2),(25,1),(42,0),(448,0),(1600,1),(12,3),(18,3),(20,0),(33,6),(36,1),(48,10),(65,3),(66,7),(68,9),(72,5),(80,6),(96,2),(129,7),(130,1),(132,4),(136,8),(144,2),(160,5),(257,9),(258,8),(260,6),(264,7),(272,5),(288,4),(513,0),(514,4),(516,5),(520,9),(528,8),(544,7),(640,6),(768,3),(1025,5),(1026,6),(1028,8),(1032,4),(1040,7),(1056,3),(1152,9),(1280,2),(2049,10),(2050,5),(2052,7),(2056,6),(2064,9),(2080,8),(2112,4),(2176,3),(2304,1),(2560,2),(3072,0)]
theorem ready3 : Ready s5_8 ban w3 :=
  prepare b3 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2,w3]
theorem ready : ∀ w ∈ books, Ready s5_8 ban w := by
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
theorem colour : Solves s5_8 := by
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
end EFL13M33Three.Seven.Short5K8

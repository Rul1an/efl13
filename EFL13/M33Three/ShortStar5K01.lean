module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short5K1
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 604684288753897488695326
theorem blocked : conflict s5_1 ban = true := by decide +kernel
theorem sizes : (table s5_1).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨439347050248360204608878294310424894789626524569540988263071263244726329183782352469802143294953320799794625087458872679346618001750484513423603577330845351936,11⟩
def b0 : List Entry := [(7,2),(25,0),(42,1),(84,1),(224,0),(12,8),(18,9),(33,6),(36,9),(48,3),(65,8),(66,6),(72,7),(129,7),(130,4),(132,3),(136,6),(144,5),(257,1),(258,10),(260,5),(264,3),(272,8),(288,7),(320,4),(384,2),(513,10),(514,0),(516,4),(520,2),(528,7),(544,5),(576,3),(640,8),(768,9),(1025,3),(1026,7),(1028,0),(1032,4),(1040,2),(1056,10),(1088,5),(1152,9),(1280,6),(1536,1),(2049,9),(2050,3),(2052,7),(2056,5),(2064,10),(2080,4),(2112,2),(2176,1),(2304,0),(2560,6),(3072,8)]
theorem ready0 : Ready s5_1 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨109836762562090938289747055954642573882109230986274871317693367657825929355253156586431154851120305129938616130356209318977200756255396578892319625441652506624,11⟩
def b1 : List Entry := [(7,2),(25,0),(42,1),(84,1),(224,0),(12,8),(18,3),(33,9),(36,3),(48,6),(65,8),(66,7),(72,6),(129,5),(130,6),(132,4),(136,7),(144,2),(257,6),(258,4),(260,10),(264,2),(272,5),(288,8),(320,3),(384,1),(513,4),(514,8),(516,0),(520,9),(528,10),(544,5),(576,2),(640,3),(768,7),(1025,3),(1026,0),(1028,6),(1032,5),(1040,8),(1056,7),(1088,4),(1152,10),(1280,9),(1536,1),(2049,1),(2050,10),(2052,7),(2056,3),(2064,9),(2080,4),(2112,5),(2176,8),(2304,0),(2560,6),(3072,2)]
theorem ready1 : Ready s5_1 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨54918381281044987468827678445107045753965526748878811677430964857860765002968163060170931067901416956748370287875123021342418702283251738027629199743494651904,11⟩
def b2 : List Entry := [(7,0),(25,2),(42,1),(84,1),(224,0),(12,4),(18,8),(33,9),(36,5),(48,4),(65,7),(66,6),(72,8),(129,8),(130,7),(132,2),(136,5),(144,3),(257,4),(258,5),(260,9),(264,6),(272,0),(288,10),(320,3),(384,1),(513,1),(514,4),(516,6),(520,3),(528,7),(544,8),(576,5),(640,10),(768,2),(1025,10),(1026,2),(1028,8),(1032,0),(1040,5),(1056,3),(1088,4),(1152,6),(1280,7),(1536,9),(2049,5),(2050,3),(2052,7),(2056,10),(2064,9),(2080,6),(2112,2),(2176,4),(2304,8),(2560,0),(3072,1)]
theorem ready2 : Ready s5_1 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s5_1 ban w := by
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
theorem colour : Solves s5_1 := by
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
end EFL13M33Three.Seven.Short5K1

module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short5K12
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 332307003897989199154555818575544350
theorem blocked : conflict s5_12 ban = true := by decide +kernel
theorem sizes : (table s5_12).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨329510287686270827193406396354150805832605382262091763696866224364354427511162300173263134245743586578475883870495635819715178254835225919181226287451359674368,11⟩
def b0 : List Entry := [(7,1),(25,2),(98,0),(388,0),(1544,0),(10,8),(12,5),(18,5),(20,9),(33,8),(36,7),(40,3),(48,6),(65,6),(68,2),(72,1),(80,3),(129,3),(130,4),(136,10),(144,7),(160,9),(192,8),(257,7),(258,6),(264,9),(272,8),(288,5),(320,4),(513,10),(514,7),(516,3),(528,1),(544,4),(576,5),(640,6),(768,2),(1025,5),(1026,3),(1028,8),(1040,4),(1056,10),(1088,9),(1152,2),(1280,1),(2049,9),(2050,2),(2052,10),(2056,4),(2064,0),(2080,1),(2112,7),(2176,5),(2304,3),(2560,8),(3072,6)]
theorem ready0 : Ready s5_12 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨329510287686270632084122001609109440512746867220091434459557885648775002637065820783484391283283724588262523434363283892659113024108413799589088614072926076928,11⟩
def b1 : List Entry := [(7,1),(25,2),(98,0),(388,2),(1544,0),(10,8),(12,6),(18,4),(20,9),(33,5),(36,3),(40,9),(48,6),(65,6),(68,7),(72,5),(80,8),(129,3),(130,6),(136,4),(144,0),(160,7),(192,9),(257,0),(258,5),(264,3),(272,7),(288,1),(320,4),(513,9),(514,3),(516,4),(528,5),(544,8),(576,2),(640,1),(768,6),(1025,4),(1026,7),(1028,5),(1040,1),(1056,2),(1088,3),(1152,10),(1280,8),(2049,8),(2050,2),(2052,0),(2056,10),(2064,3),(2080,4),(2112,1),(2176,5),(2304,9),(2560,7),(3072,6)]
theorem ready1 : Ready s5_12 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨494265431529404875025118831281608617933664376438680131820483815750939460798225458304912322802963521561009559893730978841576436370258984928949200411737148358656,11⟩
def b2 : List Entry := [(7,1),(25,2),(98,0),(388,2),(1544,0),(10,8),(12,3),(18,5),(20,9),(33,4),(36,6),(40,9),(48,7),(65,3),(68,8),(72,4),(80,6),(129,7),(130,4),(136,1),(144,0),(160,10),(192,5),(257,9),(258,3),(264,6),(272,8),(288,5),(320,7),(513,8),(514,7),(516,4),(528,3),(544,2),(576,9),(640,6),(768,1),(1025,5),(1026,6),(1028,10),(1040,1),(1056,3),(1088,2),(1152,8),(1280,4),(2049,6),(2050,2),(2052,7),(2056,10),(2064,4),(2080,8),(2112,1),(2176,3),(2304,0),(2560,5),(3072,9)]
theorem ready2 : Ready s5_12 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w3 : Ink := ⟨494265431529404875025118831282994952780724778519954825925433584833584355114952655958963210410050539230604747689560007489498110623388007910825167746392870879232,11⟩
def b3 : List Entry := [(7,2),(25,1),(98,0),(388,0),(1544,0),(10,4),(12,3),(18,8),(20,9),(33,7),(36,5),(40,9),(48,6),(65,4),(68,1),(72,10),(80,5),(129,3),(130,6),(136,8),(144,4),(160,2),(192,7),(257,5),(258,9),(264,6),(272,7),(288,3),(320,8),(513,9),(514,7),(516,6),(528,3),(544,4),(576,2),(640,10),(768,1),(1025,8),(1026,3),(1028,7),(1040,2),(1056,1),(1088,6),(1152,5),(1280,4),(2049,6),(2050,10),(2052,4),(2056,7),(2064,0),(2080,8),(2112,3),(2176,1),(2304,2),(2560,5),(3072,9)]
theorem ready3 : Ready s5_12 ban w3 :=
  prepare b3 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2,w3]
theorem ready : ∀ w ∈ books, Ready s5_12 ban w := by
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
theorem colour : Solves s5_12 := by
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
end EFL13M33Three.Seven.Short5K12

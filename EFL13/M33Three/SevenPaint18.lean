module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case18
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 40579674489029243195160356257990
theorem blocked : conflict s7_18 ban = true := by decide +kernel
theorem sizes : (table s7_18).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨219673525124180571786154722025291794047457377235492159209189672559386513108493521534334549217292686685288619543504043596350560168477677439817071538882125062144,11⟩
def b0 : List Entry := [(133,1),(274,2),(1064,0),(67,0),(524,2),(112,1),(896,0),(6,5),(9,6),(10,3),(17,5),(20,8),(24,4),(33,3),(34,7),(36,4),(68,7),(72,5),(130,4),(136,9),(144,7),(160,8),(192,6),(257,7),(260,3),(264,8),(288,5),(320,4),(513,4),(514,9),(528,3),(544,6),(576,8),(1025,9),(1026,8),(1028,6),(1040,10),(1088,2),(1152,3),(1280,1),(1536,7),(2049,8),(2050,1),(2052,0),(2056,7),(2064,9),(2080,2),(2112,3),(2176,10),(2304,6),(2560,5),(3072,4)]
theorem ready0 : Ready s7_18 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨219673525124181181502668455614275263467868489452748756154256601053739773776979855835490158497890978828812857058889241767106498867806100108023697158700491431936,11⟩
def b1 : List Entry := [(133,1),(274,2),(1064,0),(67,0),(524,2),(112,1),(896,0),(6,6),(9,6),(10,8),(17,9),(20,8),(24,4),(33,5),(34,7),(36,3),(68,7),(72,9),(130,3),(136,5),(144,6),(160,4),(192,8),(257,3),(260,4),(264,7),(288,8),(320,5),(513,4),(514,5),(528,7),(544,6),(576,3),(1025,8),(1026,1),(1028,5),(1040,3),(1088,2),(1152,7),(1280,6),(1536,9),(2049,7),(2050,10),(2052,0),(2056,3),(2064,5),(2080,2),(2112,6),(2176,9),(2304,1),(2560,8),(3072,4)]
theorem ready1 : Ready s7_18 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨439347050248359094924823299174659851929814025302662921205478065953697146814162346407569446115344056166724237961153559535974175616780933719713031728250067578880,11⟩
def b2 : List Entry := [(133,0),(274,0),(1064,0),(67,2),(524,2),(112,1),(896,1),(6,1),(9,7),(10,6),(17,3),(20,6),(24,8),(33,8),(34,4),(36,7),(68,3),(72,10),(130,8),(136,3),(144,9),(160,5),(192,6),(257,5),(260,8),(264,9),(288,6),(320,4),(513,4),(514,5),(528,7),(544,3),(576,8),(1025,1),(1026,3),(1028,4),(1040,5),(1088,9),(1152,2),(1280,7),(1536,6),(2049,6),(2050,10),(2052,9),(2056,1),(2064,4),(2080,2),(2112,5),(2176,7),(2304,3),(2560,0),(3072,8)]
theorem ready2 : Ready s7_18 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w3 : Ink := ⟨329510287686269315096452337048354276550954234748598697911210582962060223262498615458033263449887051276271029609883725641386074871019772044535717912104739803136,11⟩
def b3 : List Entry := [(133,0),(274,0),(1064,0),(67,2),(524,2),(112,1),(896,1),(6,5),(9,1),(10,4),(17,4),(20,7),(24,3),(33,7),(34,6),(36,8),(68,4),(72,5),(130,3),(136,7),(144,8),(160,5),(192,6),(257,9),(260,6),(264,8),(288,4),(320,3),(513,5),(514,8),(528,6),(544,3),(576,7),(1025,3),(1026,7),(1028,1),(1040,9),(1088,8),(1152,2),(1280,5),(1536,4),(2049,8),(2050,1),(2052,3),(2056,9),(2064,5),(2080,2),(2112,10),(2176,4),(2304,7),(2560,0),(3072,6)]
theorem ready3 : Ready s7_18 ban w3 :=
  prepare b3 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w4 : Ink := ⟨439347050248360046082584723577156516163159564167754941998054418271785966691429429432122931784077875206518869159294696771238594305576328536286762480782412099584,11⟩
def b4 : List Entry := [(133,0),(274,0),(1064,0),(67,1),(524,1),(112,2),(896,2),(6,2),(9,3),(10,5),(17,4),(20,8),(24,7),(33,7),(34,4),(36,6),(68,7),(72,4),(130,6),(136,8),(144,3),(160,1),(192,5),(257,5),(260,4),(264,6),(288,8),(320,3),(513,6),(514,9),(528,10),(544,3),(576,8),(1025,2),(1026,3),(1028,5),(1040,1),(1088,6),(1152,9),(1280,7),(1536,4),(2049,10),(2050,7),(2052,3),(2056,2),(2064,6),(2080,9),(2112,0),(2176,4),(2304,1),(2560,5),(3072,8)]
theorem ready4 : Ready s7_18 ban w4 :=
  prepare b4 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2,w3,w4]
theorem ready : ∀ w ∈ books, Ready s7_18 ban w := by
  intro w hw
  simp only [books,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl
  · exact ready0
  · exact ready1
  · exact ready2
  · exact ready3
  · exact ready4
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
theorem colour : Solves s7_18 := by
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
end EFL13M33Three.Seven.Case18

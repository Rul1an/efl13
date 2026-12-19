module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case7
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 2722258935372461281400468815174832573960
theorem blocked : conflict s7_7 ban = true := by decide +kernel
theorem sizes : (table s7_7).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨426801559613519471917557669157623787000677710539978762456480772280380052057207957532099935707797889277736125277750557448462184437757928665581360,11⟩
def b0 : List Entry := [(521,1),(82,1),(164,1),(3073,0),(262,2),(56,3),(448,0),(3,3),(5,7),(10,4),(12,0),(17,9),(20,5),(33,5),(34,0),(65,8),(68,3),(72,2),(96,4),(129,6),(130,7),(136,5),(144,2),(257,4),(264,6),(272,8),(288,9),(514,6),(516,8),(528,0),(544,7),(576,9),(640,4),(768,5),(1026,5),(1028,4),(1032,8),(1040,7),(1056,2),(1088,6),(1152,9),(1280,1),(1536,3),(2050,9),(2052,6),(2056,10),(2064,4),(2080,8),(2112,5),(2176,3),(2304,7),(2560,2)]
theorem ready0 : Ready s7_7 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨609716513733593805856847392739902703463004657994298513421705473918928370122008792530337173501007149771029096155069787816505740257873980120499024,11⟩
def b1 : List Entry := [(521,1),(82,2),(164,2),(3073,0),(262,0),(56,5),(448,1),(3,5),(5,3),(10,4),(12,6),(17,6),(20,4),(33,9),(34,1),(65,4),(68,8),(72,7),(96,3),(129,7),(130,3),(136,8),(144,0),(257,8),(264,10),(272,3),(288,6),(514,6),(516,9),(528,8),(544,7),(576,0),(640,4),(768,5),(1026,7),(1028,5),(1032,3),(1040,1),(1056,8),(1088,9),(1152,6),(1280,4),(1536,2),(2050,8),(2052,1),(2056,9),(2064,7),(2080,4),(2112,6),(2176,5),(2304,2),(2560,3)]
theorem ready1 : Ready s7_7 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨426801559613515583681541304430866757176724669658301006915136405095749943948387540749743443497526245004619589120248308983404986007862766120404512,11⟩
def b2 : List Entry := [(521,1),(82,1),(164,1),(3073,0),(262,0),(56,2),(448,2),(3,2),(5,6),(10,5),(12,8),(17,7),(20,5),(33,3),(34,4),(65,8),(68,3),(72,0),(96,7),(129,4),(130,3),(136,6),(144,0),(257,5),(264,4),(272,3),(288,6),(514,8),(516,7),(528,6),(544,0),(576,4),(640,5),(768,9),(1026,6),(1028,2),(1032,10),(1040,4),(1056,9),(1088,5),(1152,8),(1280,7),(1536,3),(2050,9),(2052,4),(2056,3),(2064,8),(2080,5),(2112,6),(2176,7),(2304,1),(2560,2)]
theorem ready2 : Ready s7_7 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w3 : Ink := ⟨426801559613515702819692223684736070621318602010410959065167358708954892144697746750824200518779403829957072585209041787546260558646654067280208,11⟩
def b3 : List Entry := [(521,1),(82,1),(164,1),(3073,0),(262,0),(56,0),(448,2),(3,5),(5,9),(10,3),(12,2),(17,4),(20,6),(33,7),(34,2),(65,8),(68,3),(72,7),(96,5),(129,3),(130,6),(136,4),(144,5),(257,6),(264,8),(272,3),(288,4),(514,4),(516,8),(528,7),(544,6),(576,9),(640,0),(768,5),(1026,7),(1028,5),(1032,6),(1040,2),(1056,8),(1088,4),(1152,9),(1280,10),(1536,3),(2050,9),(2052,4),(2056,5),(2064,8),(2080,3),(2112,6),(2176,7),(2304,1),(2560,2)]
theorem ready3 : Ready s7_7 ban w3 :=
  prepare b3 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2,w3]
theorem ready : ∀ w ∈ books, Ready s7_7 ban w := by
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
theorem colour : Solves s7_7 := by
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
end EFL13M33Three.Seven.Case7

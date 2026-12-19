module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K12
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 40579676301163584908431357820958
theorem blocked : conflict s6_12 ban = true := by decide +kernel
theorem sizes : (table s6_12).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨109836762562091218759343373413159196195608094023987782066426792334352322744407783543757615406346600892669866424708123822573242950602253200830481138152404680704,11⟩
def b0 : List Entry := [(7,1),(25,2),(42,0),(196,2),(336,1),(896,0),(12,9),(18,6),(20,0),(33,3),(36,4),(48,10),(65,6),(66,8),(72,7),(96,5),(129,8),(130,5),(136,6),(144,3),(160,7),(257,7),(258,3),(260,8),(264,4),(288,2),(513,4),(514,2),(516,6),(520,1),(528,5),(544,9),(576,3),(1025,0),(1026,10),(1028,5),(1032,3),(1040,7),(1056,1),(1088,4),(1152,9),(1280,6),(1536,8),(2049,5),(2050,4),(2052,3),(2056,10),(2064,8),(2080,6),(2112,0),(2176,1),(2304,9),(2560,7),(3072,2)]
theorem ready0 : Ready s6_12 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨329510287686269668732030302532022529603397976570552829383696419334047288951189988723188755893110170157596368563320868669916719597067592811066410440590053343232,11⟩
def b1 : List Entry := [(7,1),(25,2),(42,0),(196,2),(336,1),(896,0),(12,5),(18,4),(20,0),(33,3),(36,8),(48,9),(65,8),(66,6),(72,7),(96,5),(129,7),(130,3),(136,1),(144,6),(160,4),(257,6),(258,5),(260,4),(264,3),(288,2),(513,4),(514,8),(516,7),(520,9),(528,5),(544,6),(576,3),(1025,5),(1026,2),(1028,10),(1032,4),(1040,3),(1056,7),(1088,0),(1152,8),(1280,9),(1536,1),(2049,0),(2050,9),(2052,3),(2056,8),(2064,10),(2080,1),(2112,4),(2176,5),(2304,7),(2560,2),(3072,6)]
theorem ready1 : Ready s6_12 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨164755143843136011118886657098218884984385470894590703950548894164818706789401162884788176584707848881336372797703190811279363879535455691315031232859994062848,11⟩
def b2 : List Entry := [(7,1),(25,2),(42,0),(196,2),(336,1),(896,0),(12,6),(18,3),(20,0),(33,3),(36,7),(48,5),(65,6),(66,8),(72,7),(96,4),(129,8),(130,4),(136,3),(144,9),(160,1),(257,7),(258,6),(260,3),(264,5),(288,9),(513,5),(514,2),(516,9),(520,4),(528,8),(544,6),(576,3),(1025,4),(1026,5),(1028,8),(1032,9),(1040,7),(1056,2),(1088,0),(1152,6),(1280,10),(1536,1),(2049,0),(2050,9),(2052,4),(2056,1),(2064,6),(2080,8),(2112,5),(2176,10),(2304,2),(2560,7),(3072,3)]
theorem ready2 : Ready s6_12 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w3 : Ink := ⟨54918381281046316650827617676298867221076602770613576222179354309873278722154979202243782021379036024768257081912211609840873560350576782577382939523070033920,11⟩
def b3 : List Entry := [(7,2),(25,1),(42,0),(196,1),(336,2),(896,0),(12,6),(18,7),(20,0),(33,3),(36,9),(48,4),(65,8),(66,6),(72,7),(96,5),(129,6),(130,5),(136,3),(144,8),(160,7),(257,7),(258,3),(260,4),(264,5),(288,1),(513,4),(514,1),(516,5),(520,2),(528,9),(544,8),(576,3),(1025,5),(1026,8),(1028,7),(1032,9),(1040,3),(1056,2),(1088,0),(1152,4),(1280,10),(1536,6),(2049,0),(2050,9),(2052,3),(2056,10),(2064,5),(2080,6),(2112,4),(2176,2),(2304,8),(2560,7),(3072,1)]
theorem ready3 : Ready s6_12 ban w3 :=
  prepare b3 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2,w3]
theorem ready : ∀ w ∈ books, Ready s6_12 ban w := by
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
theorem colour : Solves s6_12 := by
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
end EFL13M33Three.Seven.Short6K12

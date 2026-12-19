module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short5K15
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 14855281283081330029800865822
theorem blocked : conflict s5_15 ban = true := by decide +kernel
theorem sizes : (table s5_15).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨54918381281045560602350588016347082508781579120756376873864188718335175490273907800414954543056945054757225492485333456720782620630208607214482405464991596544,11⟩
def b0 : List Entry := [(7,1),(25,0),(98,2),(392,1),(672,0),(10,7),(12,3),(18,3),(20,2),(33,8),(36,9),(40,4),(48,1),(65,5),(68,0),(72,9),(80,4),(129,7),(130,5),(132,8),(144,6),(192,3),(257,4),(258,10),(260,6),(272,5),(288,3),(320,8),(513,6),(514,4),(516,7),(520,5),(528,10),(576,1),(768,2),(1025,3),(1026,0),(1028,4),(1032,10),(1040,7),(1056,5),(1088,6),(1152,2),(1280,9),(1536,8),(2049,2),(2050,8),(2052,5),(2056,6),(2064,9),(2080,10),(2112,7),(2176,4),(2304,0),(2560,3),(3072,1)]
theorem ready0 : Ready s5_15 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨109836762562091389479967218816872355383138030903665031280821392206716208851845568783352322644924817574088868943854718898204353574333512280854414752923883929600,11⟩
def b1 : List Entry := [(7,2),(25,0),(98,1),(392,1),(672,0),(10,6),(12,8),(18,10),(20,4),(33,4),(36,7),(40,2),(48,6),(65,8),(68,6),(72,9),(80,5),(129,6),(130,4),(132,5),(144,9),(192,3),(257,3),(258,8),(260,0),(272,2),(288,9),(320,7),(513,9),(514,5),(516,1),(520,3),(528,7),(576,2),(768,4),(1025,7),(1026,9),(1028,3),(1032,4),(1040,1),(1056,10),(1088,0),(1152,8),(1280,5),(1536,6),(2049,1),(2050,0),(2052,9),(2056,7),(2064,3),(2080,5),(2112,4),(2176,10),(2304,6),(2560,8),(3072,2)]
theorem ready1 : Ready s5_15 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨164755143843135096544116056712271564222194279742170401235835710879507882368917409022597275061866942437224576207000729192317622172691690986408422747678351294464,11⟩
def b2 : List Entry := [(7,2),(25,1),(98,0),(392,0),(672,1),(10,6),(12,3),(18,8),(20,6),(33,6),(36,5),(40,2),(48,9),(65,3),(68,1),(72,9),(80,7),(129,7),(130,4),(132,10),(144,3),(192,6),(257,5),(258,9),(260,4),(272,2),(288,3),(320,8),(513,9),(514,3),(516,0),(520,8),(528,5),(576,4),(768,7),(1025,4),(1026,5),(1028,8),(1032,7),(1040,0),(1056,10),(1088,2),(1152,9),(1280,1),(1536,6),(2049,0),(2050,1),(2052,9),(2056,10),(2064,4),(2080,7),(2112,5),(2176,8),(2304,6),(2560,2),(3072,3)]
theorem ready2 : Ready s5_15 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2]
theorem ready : ∀ w ∈ books, Ready s5_15 ban w := by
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
theorem colour : Solves s5_15 := by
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
end EFL13M33Three.Seven.Short5K15

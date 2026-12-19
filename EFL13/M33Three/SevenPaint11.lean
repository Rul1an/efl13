module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case11
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 24760616535773398984104691816
theorem blocked : conflict s7_11 ban = true := by decide +kernel
theorem sizes : (table s7_11).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨219673525124180718118118018089702095668285984653491974520331596721717179258117660356942154831349837397526017171546278962579283806014304119789084568235100341104,11⟩
def b0 : List Entry := [(73,2),(530,0),(1156,1),(2081,0),(262,2),(56,1),(448,0),(3,7),(5,3),(10,5),(12,0),(17,4),(20,6),(34,6),(36,8),(66,8),(68,4),(80,5),(96,3),(129,6),(130,4),(136,3),(144,8),(160,5),(257,1),(264,6),(272,7),(288,4),(513,5),(516,7),(520,4),(544,2),(576,1),(640,9),(768,8),(1025,8),(1026,9),(1032,7),(1040,2),(1056,10),(1088,6),(1280,5),(1536,3),(2050,1),(2052,5),(2056,8),(2064,3),(2112,7),(2176,2),(2304,9),(2560,6),(3072,4)]
theorem ready0 : Ready s7_11 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨54918381281045511825029489334261991831487173585643929042102424090965138030536104466378685053528984166374873392384393465566882468632170092589044792903061341088,11⟩
def b1 : List Entry := [(73,8),(530,0),(1156,0),(2081,0),(262,2),(56,1),(448,1),(3,10),(5,3),(10,4),(12,5),(17,2),(20,7),(34,3),(36,8),(66,9),(68,6),(80,3),(96,4),(129,4),(130,6),(136,3),(144,5),(160,7),(257,7),(264,0),(272,4),(288,6),(513,1),(516,9),(520,6),(544,2),(576,7),(640,8),(768,5),(1025,6),(1026,5),(1032,7),(1040,8),(1056,9),(1088,2),(1280,3),(1536,4),(2050,7),(2052,4),(2056,2),(2064,6),(2112,5),(2176,9),(2304,8),(2560,3),(3072,1)]
theorem ready1 : Ready s7_11 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨274591906405224681263202624087811727666575030046741465366649260074728878574934029295976835498727918336504511520681801036383623443683014927529252061410979414432,11⟩
def b2 : List Entry := [(73,0),(530,0),(1156,0),(2081,4),(262,2),(56,1),(448,1),(3,10),(5,1),(10,8),(12,6),(17,7),(20,4),(34,6),(36,7),(66,5),(68,3),(80,6),(96,8),(129,2),(130,3),(136,10),(144,5),(160,9),(257,3),(264,4),(272,8),(288,5),(513,6),(516,5),(520,3),(544,2),(576,7),(640,4),(768,9),(1025,9),(1026,1),(1032,7),(1040,2),(1056,3),(1088,4),(1280,6),(1536,8),(2050,7),(2052,8),(2056,9),(2064,3),(2112,2),(2176,6),(2304,0),(2560,1),(3072,5)]
theorem ready2 : Ready s7_11 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w3 : Ink := ⟨274591906405224669068872349415823566514058106310699409159953495786781291373080512963270716611266240674756606891701229541073911925637557387403805262119581582960,11⟩
def b3 : List Entry := [(73,4),(530,0),(1156,0),(2081,2),(262,2),(56,1),(448,1),(3,7),(5,6),(10,3),(12,10),(17,9),(20,4),(34,6),(36,3),(66,5),(68,7),(80,3),(96,0),(129,8),(130,9),(136,7),(144,2),(160,5),(257,5),(264,6),(272,8),(288,7),(513,3),(516,9),(520,5),(544,8),(576,2),(640,6),(768,4),(1025,1),(1026,8),(1032,2),(1040,6),(1056,4),(1088,9),(1280,3),(1536,7),(2050,4),(2052,8),(2056,9),(2064,7),(2112,6),(2176,3),(2304,0),(2560,1),(3072,5)]
theorem ready3 : Ready s7_11 ban w3 :=
  prepare b3 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w4 : Ink := ⟨54918381281045328910075369256597599686520807728363966368835932435376053038344667376264186234563317300134680233172730815968364981506315754887846652165791089712,10⟩
def b4 : List Entry := [(73,1),(530,0),(1156,2),(2081,0),(262,1),(56,2),(448,0),(3,3),(5,4),(10,5),(12,8),(17,7),(20,6),(34,4),(36,7),(66,2),(68,5),(80,9),(96,3),(129,5),(130,9),(136,7),(144,3),(160,8),(257,2),(264,6),(272,4),(288,5),(513,9),(516,3),(520,4),(544,6),(576,8),(640,1),(768,7),(1025,6),(1026,7),(1032,0),(1040,8),(1056,9),(1088,4),(1280,3),(1536,5),(2050,6),(2052,9),(2056,3),(2064,5),(2112,7),(2176,4),(2304,8),(2560,2),(3072,1)]
theorem ready4 : Ready s7_11 ban w4 :=
  prepare b4 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2,w3,w4]
theorem ready : ∀ w ∈ books, Ready s7_11 ban w := by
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
theorem colour : Solves s7_11 := by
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
end EFL13M33Three.Seven.Case11

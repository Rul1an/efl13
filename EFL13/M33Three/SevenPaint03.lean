module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case3
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 24760616535953573744919988322
theorem blocked : conflict s7_3 ban = true := by decide +kernel
theorem sizes : (table s7_3).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨54918381281044926497176305084283534600479212478849236857033631158082369417885145238226222758589042902928139245419890607223070738282569072739273887361393756416,11⟩
def b0 : List Entry := [(67,2),(524,2),(1168,0),(2081,3),(262,0),(56,1),(448,1),(5,9),(9,0),(10,10),(17,4),(18,6),(20,3),(34,4),(36,6),(68,4),(72,7),(80,5),(96,0),(129,6),(130,8),(132,5),(136,3),(160,2),(257,8),(264,5),(272,9),(288,7),(513,1),(514,9),(528,8),(544,5),(576,6),(640,7),(768,3),(1025,5),(1026,7),(1028,8),(1032,6),(1056,9),(1088,3),(1280,2),(1536,4),(2050,5),(2052,7),(2056,4),(2064,2),(2112,8),(2176,9),(2304,6),(2560,0),(3072,1)]
theorem ready0 : Ready s7_3 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨219673525124180108401604284494569473049292494687356857358792160407961936280511374760522255418936566222946442973754789002772385497008216476238779132491948568832,11⟩
def b1 : List Entry := [(67,2),(524,2),(1168,0),(2081,0),(262,0),(56,1),(448,1),(5,1),(9,3),(10,4),(17,7),(18,6),(20,8),(34,3),(36,5),(68,4),(72,0),(80,5),(96,6),(129,8),(130,7),(132,3),(136,5),(160,2),(257,6),(264,7),(272,3),(288,4),(513,4),(514,5),(528,10),(544,7),(576,8),(640,6),(768,9),(1025,5),(1026,9),(1028,7),(1032,6),(1056,8),(1088,3),(1280,2),(1536,1),(2050,1),(2052,6),(2056,8),(2064,2),(2112,7),(2176,9),(2304,5),(2560,3),(3072,4)]
theorem ready1 : Ready s7_3 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨54918381281046341039488167014150405494761542789166866843000284028879936285118073354807025426373380589983976426027267508179350570987481572447906779928134624768,10⟩
def b2 : List Entry := [(67,0),(524,0),(1168,0),(2081,3),(262,1),(56,1),(448,2),(5,6),(9,2),(10,7),(17,7),(18,8),(20,5),(34,4),(36,8),(68,3),(72,9),(80,4),(96,5),(129,8),(130,3),(132,7),(136,4),(160,6),(257,5),(264,8),(272,6),(288,7),(513,1),(514,2),(528,3),(544,9),(576,6),(640,5),(768,4),(1025,4),(1026,6),(1028,9),(1032,5),(1056,2),(1088,7),(1280,3),(1536,8),(2050,5),(2052,4),(2056,6),(2064,2),(2112,8),(2176,9),(2304,0),(2560,7),(3072,1)]
theorem ready2 : Ready s7_3 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w3 : Ink := ⟨54918381281045719128644158754936062647892505349885085653985519573123372195498431809658926332181783013052437393356680065361183987210566521319442110201111081984,11⟩
def b3 : List Entry := [(67,1),(524,1),(1168,2),(2081,0),(262,2),(56,3),(448,0),(5,4),(9,7),(10,0),(17,9),(18,5),(20,10),(34,8),(36,6),(68,3),(72,8),(80,4),(96,5),(129,6),(130,4),(132,7),(136,5),(160,1),(257,5),(264,4),(272,1),(288,10),(513,2),(514,7),(528,0),(544,9),(576,6),(640,3),(768,8),(1025,8),(1026,6),(1028,0),(1032,9),(1056,4),(1088,7),(1280,3),(1536,5),(2050,3),(2052,5),(2056,6),(2064,8),(2112,2),(2176,9),(2304,7),(2560,4),(3072,1)]
theorem ready3 : Ready s7_3 ban w3 :=
  prepare b3 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2,w3]
theorem ready : ∀ w ∈ books, Ready s7_3 ban w := by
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
theorem colour : Solves s7_3 := by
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
end EFL13M33Three.Seven.Case3

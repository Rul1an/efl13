module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case13
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 40579679324142225772943430436034
theorem blocked : conflict s7_13 ban = true := by decide +kernel
theorem sizes : (table s7_13).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨164755143843136486697767369299337248209146330131918666922990134862127764836894064719438196807524647017094908337123965354908527997521996799670346557776985286656,11⟩
def b0 : List Entry := [(131,1),(276,0),(552,0),(1089,0),(14,2),(112,1),(896,2),(5,8),(9,6),(17,3),(18,8),(24,5),(33,7),(34,4),(36,3),(66,7),(68,5),(72,9),(132,6),(136,3),(144,7),(160,8),(192,4),(257,4),(258,5),(264,8),(288,6),(320,3),(513,5),(514,3),(516,1),(528,10),(576,6),(1026,6),(1028,9),(1032,1),(1040,4),(1056,2),(1152,5),(1280,7),(1536,8),(2049,2),(2050,0),(2052,4),(2056,7),(2064,6),(2080,5),(2112,8),(2176,10),(2304,1),(2560,9),(3072,3)]
theorem ready0 : Ready s7_13 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨54918381281046926367341351265585597389282183884473250063298720503043979499447377034167269334128501674664867671393461565172942745716733444550742090694908999168,11⟩
def b1 : List Entry := [(131,1),(276,1),(552,1),(1089,0),(14,4),(112,2),(896,0),(5,6),(9,7),(17,4),(18,3),(24,0),(33,8),(34,9),(36,0),(66,6),(68,3),(72,5),(132,8),(136,9),(144,6),(160,5),(192,4),(257,5),(258,7),(264,2),(288,3),(320,8),(513,3),(514,5),(516,2),(528,9),(576,7),(1026,2),(1028,9),(1032,3),(1040,5),(1056,4),(1152,7),(1280,6),(1536,8),(2049,2),(2050,0),(2052,5),(2056,6),(2064,8),(2080,7),(2112,9),(2176,3),(2304,4),(2560,10),(3072,1)]
theorem ready1 : Ready s7_13 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨329510287686269522400067006468413702816026156972232763981443574961118068744513251606907536382495923555531944560265263685945712675262066929984444220281275646976,11⟩
def b2 : List Entry := [(131,1),(276,0),(552,0),(1089,0),(14,2),(112,1),(896,2),(5,4),(9,8),(17,5),(18,8),(24,7),(33,7),(34,5),(36,3),(66,6),(68,9),(72,5),(132,5),(136,4),(144,3),(160,6),(192,7),(257,6),(258,3),(264,1),(288,4),(320,8),(513,3),(514,7),(516,8),(528,6),(576,4),(1026,4),(1028,1),(1032,3),(1040,9),(1056,2),(1152,8),(1280,7),(1536,5),(2049,2),(2050,0),(2052,7),(2056,10),(2064,4),(2080,8),(2112,3),(2176,9),(2304,5),(2560,1),(3072,6)]
theorem ready2 : Ready s7_13 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w3 : Ink := ⟨54918381281045755711634982767762338902820187084496702289189688720980909953316546195399627329519620829962930753974866738065198243711834272684310739172809270016,11⟩
def b3 : List Entry := [(131,2),(276,0),(552,0),(1089,0),(14,1),(112,1),(896,1),(5,3),(9,6),(17,8),(18,5),(24,7),(33,4),(34,8),(36,6),(66,3),(68,5),(72,4),(132,7),(136,3),(144,4),(160,5),(192,8),(257,7),(258,4),(264,8),(288,2),(320,6),(513,5),(514,6),(516,2),(528,9),(576,7),(1026,7),(1028,4),(1032,2),(1040,3),(1056,9),(1152,6),(1280,5),(1536,8),(2049,9),(2050,0),(2052,8),(2056,5),(2064,6),(2080,7),(2112,2),(2176,10),(2304,3),(2560,4),(3072,1)]
theorem ready3 : Ready s7_13 ban w3 :=
  prepare b3 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w4 : Ink := ⟨219673525124180193761916207194988271776281906017388904227756395373883012753364593529568808584256059819744346511668406948823461428864816472445460782316685506816,11⟩
def b4 : List Entry := [(131,2),(276,2),(552,2),(1089,0),(14,0),(112,1),(896,0),(5,9),(9,3),(17,6),(18,8),(24,5),(33,10),(34,7),(36,4),(66,3),(68,5),(72,4),(132,3),(136,1),(144,4),(160,9),(192,8),(257,5),(258,4),(264,6),(288,3),(320,7),(513,4),(514,1),(516,10),(528,7),(576,6),(1026,6),(1028,1),(1032,10),(1040,3),(1056,5),(1152,7),(1280,9),(1536,8),(2049,8),(2050,5),(2052,7),(2056,9),(2064,10),(2080,0),(2112,2),(2176,6),(2304,1),(2560,3),(3072,4)]
theorem ready4 : Ready s7_13 ban w4 :=
  prepare b4 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2,w3,w4]
theorem ready : ∀ w ∈ books, Ready s7_13 ban w := by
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
theorem colour : Solves s7_13 := by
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
end EFL13M33Three.Seven.Case13

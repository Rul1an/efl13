module
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.B11N008
open EFLM30Two EFLM30Two.Pivot EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def T8 : Cert := .fork 1 7 [.fork 0 1 [.fork 2 9 [.fork 7 9 [.fork 9 10 []]]]]
def k8 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 1050, 2146, 3204]
theorem c8 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k8) : Colorable Q :=
  fixed_color (fastSound 22 k8 (candidates k8) T8 (by decide +kernel)) g sk
private def T9_0 : Cert := .fork 2 9 [.fork 7 9 [.fork 7 10 [.fork 0 10 [.fork 9 11 [.fork 3 7 [.fork 4 7 [.fork 6 8 [.leaf 24126638863550560997666271865351203789991161]],.fork 4 7 [.fork 6 8 [.leaf 24126639335781636225737927957300527549918545]]]]]],.fork 8 9 [.fork 7 10 [.fork 0 10 [.fork 3 7 [.fork 4 7 [.leaf 576074322192439629680176854797227471848967952727],.fork 4 7 [.leaf 604725303117175491012525506562375151764053128263]]]]]],.fork 2 10 [.fork 9 11 [.fork 7 9 [.fork 8 10 [.fork 2 3 [.fork 2 4 [.fork 0 6 [.leaf 1488151759765761542795580177554290276726376,.leaf 1595922304809128951128738504370420594057598]],.fork 2 4 [.fork 0 6 [.leaf 1488250968689776785827448896707469518382072,.leaf 1626156965145821784978045226739938765597683]]]]]]]]
private def T9_1 : Cert := .fork 2 9 [.fork 7 9 [.fork 7 10 [.fork 0 10 [.fork 9 11 [.fork 3 7 [.fork 4 7 [.fork 5 8 [.leaf 24126639335781636225738031762291599281048349]],.fork 4 7 [.fork 5 8 [.leaf 24126638863550560997666375670342275521120965]]]]]],.fork 8 9 [.fork 7 10 [.fork 0 10 [.fork 3 7 [.fork 4 7 [.leaf 604725303117175491012525506545074319926043434601],.fork 4 7 [.leaf 576074322192439629680176854779926640010958259065]]]]]],.fork 2 10 [.fork 9 11 [.fork 7 9 [.fork 8 10 [.fork 2 3 [.fork 2 4 [.fork 0 5 [.leaf 122459364979403413533177521609807103952484,.leaf 1626156965145821784978668056686173377003467]],.fork 2 4 [.fork 0 5 [.leaf 122360122010947735854686713724728770572516,.leaf 1595922304809128951129361334316664994232034]]]]]]]]
private def T9 : Cert := .fork 1 5 [.fork 1 6 [T9_0],.fork 0 1 [T9_1]]
def k9 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 1050, 2182, 3168]
theorem c9 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k9) : Colorable Q :=
  fixed_color (fastSound 22 k9 (candidates k9) T9 (by decide +kernel)) g sk
private def T10_0 : Cert := .fork 2 3 [.fork 2 4 [.fork 4 7 [.fork 4 5 [.fork 5 6 [.fork 0 6 [.fork 4 8 [.fork 5 10 [.leaf 675366193649216013323478690355482060660]]]],.fork 0 4 [.fork 5 6 [.fork 3 6 [.fork 0 3 [.leaf 468256533633542897891310117464678308570]]]]],.fork 6 7 [.fork 7 10 [.fork 9 10 [.fork 0 10 [.leaf 1577867565496351503156735521913162304808892]]]]]],.fork 2 4 [.fork 3 7 [.fork 3 5 [.fork 5 6 [.fork 0 6 [.fork 3 8 [.fork 5 10 [.leaf 675366193649216013275568694494408955524]]]],.fork 0 3 [.fork 5 6 [.fork 4 6 [.fork 0 4 [.leaf 468256533633542897923250114705934314602]]]]],.fork 6 7 [.fork 7 10 [.fork 9 10 [.fork 0 10 [.leaf 1577970562764782556138212632689958753696164]]]]]]]
private def T10_1 : Cert := .fork 1 2 [.fork 1 6 [.fork 2 9 [T10_0,.fork 9 11 [.fork 7 9 [.fork 2 3 [.fork 2 4 [.fork 6 7 [.fork 7 8 [.fork 3 8 [.leaf 163993494714919931602799841527690602346970574]],.fork 3 6 [.fork 4 6 [.fork 3 7 [.fork 3 8 []]]]]],.fork 2 4 [.fork 6 7 [.fork 7 8 [.fork 4 8 [.leaf 164002766512703418647022330774780617065256566]],.fork 4 6 [.fork 3 6 [.fork 4 7 [.fork 4 8 []]]]]]]]]]],.fork 0 1 [.fork 2 9 [.fork 2 3 [.fork 2 4 [.fork 7 10 [.fork 9 10 [.fork 8 9 [.fork 0 10 [.fork 3 11 [.leaf 52414934501058797742959910813435337086204654]]]],.fork 9 10 [.fork 0 10 [.fork 9 11 [.fork 3 11 [.fork 3 7 [.leaf 5224918772008211323344469014379523923521]]]]]]],.fork 0 2 [.fork 7 10 [.fork 9 10 [.fork 8 9 [.fork 0 10 [.fork 4 11 [.leaf 52415110072340341382194237181815220749274652]]]],.fork 9 10 [.fork 0 10 [.fork 9 11 [.fork 4 11 [.fork 4 7 [.leaf 5225077288303585253865218126057517578289]]]]]]]]]]]
private def T10 : Cert := T10_1
def k10 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 1050, 2210, 3140]
theorem c10 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k10) : Colorable Q :=
  fixed_color (fastSound 22 k10 (candidates k10) T10 (by decide +kernel)) g sk
private def T11 : Cert := .fork 0 8 [.fork 7 8 [.fork 2 9 [.fork 9 10 []]]]
def k11 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 1304, 2400, 3204]
theorem c11 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k11) : Colorable Q :=
  fixed_color (fastSound 22 k11 (candidates k11) T11 (by decide +kernel)) g sk
private def T12 : Cert := .fork 8 9 [.fork 9 11 []]
def k12 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 1304, 2464, 3140]
theorem c12 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k12) : Colorable Q :=
  fixed_color (fastSound 22 k12 (candidates k12) T12 (by decide +kernel)) g sk
private def T13 : Cert := .fork 9 11 [.fork 9 10 [.fork 2 9 [.fork 1 10 [.fork 6 10 [.fork 1 12 [.fork 0 12 [.fork 4 8 [.fork 3 7 [.leaf 3559742544998380217053705504250731186169988110],.fork 3 7 [.leaf 3449428659000400241379144442322150461753115667]]]]],.fork 0 10 [.fork 8 12 [.fork 0 12 [.fork 4 8 [.fork 5 8 [.fork 2 6 [.leaf 1085364489141076787187524370023381888582769,.leaf 1274800334274714363833624134253392798814064]],.fork 5 8 [.fork 2 6 [.leaf 1236864063663620675712369093893224034442153,.leaf 1270517553159132091797547758371310750099204]]]]]]]]]]
def k13 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 3084, 5168, 6336]
theorem c13 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k13) : Colorable Q :=
  fixed_color (fastSound 22 k13 (candidates k13) T13 (by decide +kernel)) g sk
private def T14 : Cert := .fork 2 9 [.fork 7 9 [.fork 9 11 []]]
def k14 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 3096, 5216, 6276]
theorem c14 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k14) : Colorable Q :=
  fixed_color (fastSound 22 k14 (candidates k14) T14 (by decide +kernel)) g sk
def models : List (List Nat) := [k8,k9,k10,k11,k12,k13,k14]
theorem all_models : ∀ k ∈ models, ∀ Q : Family, EFLLeeg15.Lineair Q → Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k → Colorable Q := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun _ => c8,fun _ => c9,fun _ => c10,fun _ => c11,fun _ => c12,fun _ => c13,fun _ => c14,True.intro⟩
end EFLM29Three.B11N008

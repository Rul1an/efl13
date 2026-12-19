module
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.B07N000
open EFLM30Two EFLM30Two.Pivot EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def T0_0 : Cert := .fork 8 9 [.fork 4 8 [.fork 5 8 [.fork 3 6 [.fork 3 7 [.fork 3 10 [.fork 1 5 [.leaf 322406123223191264233206204181725707977631563,.leaf 1730692067040662874907000522692046970555146]]],.fork 3 10 [.fork 3 5 [.fork 1 5 [.fork 2 5 [.leaf 21471890467251915549815929477437916140805963],.leaf 306892691926296286850108093068051189927618007]]]]],.fork 3 8 [.fork 3 6 [.fork 3 7 [.fork 3 10 [.fork 1 4 [.leaf 322406096170325476662482210669427802567769299,.leaf 1730691873277853507477298191887724966410258]]],.fork 3 10 [.fork 3 4 [.fork 1 4 [.fork 2 4 [.leaf 21471890467251915549815933162822213159795983],.leaf 306892691732204338293944942893428013471127699]]]]]],.fork 4 8 [.fork 5 8 [.fork 3 6 [.fork 3 7 [.fork 3 10 [.fork 1 5 [.fork 2 5 [.leaf 21471890404372021605358156726149939328237963],.leaf 306892691935970300391559358219440521715293099]]],.fork 3 5 [.fork 3 10 [.leaf 708379689484236473281701952836179064596727074323]]]],.fork 3 8 [.fork 3 6 [.fork 3 7 [.fork 3 10 [.fork 1 4 [.fork 2 4 [.leaf 21471890404372021605358160411534236347227983],.leaf 306892691857964312661732230904755624127573111]]],.fork 3 4 [.fork 3 10 [.leaf 708379618793777692543238184154113689006448658759]]]]]]
private def T0_1 : Cert := .fork 8 9 [.fork 4 8 [.fork 5 8 [.fork 3 6 [.fork 3 7 [.fork 3 10 [.fork 1 5 [.fork 2 5 [.leaf 21471890404372020102217561843277750114589271],.leaf 306892691926296470322698022981112331809447995]]],.fork 3 5 [.fork 3 10 [.leaf 708354042953011534952135371815363091478334299670]]]],.fork 3 8 [.fork 3 6 [.fork 3 7 [.fork 3 10 [.fork 1 4 [.fork 2 4 [.leaf 21471890404372020102217565528662047133579291],.leaf 306892691732204521766534872806489155351586759]]],.fork 3 4 [.fork 3 10 [.leaf 708353972262552754206615440182959972672417822462]]]]],.fork 4 8 [.fork 5 8 [.fork 3 6 [.fork 3 7 [.fork 3 10 [.fork 1 5 [.leaf 322406124858068545793687726388273279541677283,.leaf 1730692076714492943768335761020236876400250]]],.fork 3 10 [.fork 3 5 [.fork 1 5 [.fork 2 5 [.leaf 21471890467251917052956524360310105354454655],.leaf 306892691935970116918969428306379379833463111]]]]],.fork 3 8 [.fork 3 6 [.fork 3 7 [.fork 3 10 [.fork 1 4 [.leaf 322406117423730137873751596205544503185685931,.leaf 1730691999037644402674656290154193742396610]]],.fork 3 10 [.fork 3 4 [.fork 1 4 [.fork 2 4 [.leaf 21471890467251917052956528045694402373444675],.leaf 306892691857964129189142300991694482247114051]]]]]]]
private def T0 : Cert := .fork 0 6 [.fork 0 7 [T0_0],.fork 0 7 [T0_1]]
def k0 : List Nat := [257, 258, 260, 513, 520, 528, 544, 576, 640, 15, 1073, 1472]
theorem c0 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k0) : Colorable Q :=
  fixed_color (fastSound 22 k0 (candidates k0) T0 (by decide +kernel)) g sk
private def T1_0 : Cert := .fork 8 9 [.fork 3 8 [.fork 4 8 [.fork 4 10 [.fork 3 10 [.fork 3 6 [.fork 2 4 [.fork 4 5 [.leaf 443629889446327500095202608968286334205981]]]]]],.fork 4 8 [.fork 3 10 [.fork 4 10 [.fork 4 6 [.fork 2 3 [.fork 3 5 [.leaf 443629889446327500095202514471253081878561]]]]]]],.fork 3 8 [.fork 4 8 [.fork 4 10 [.fork 3 10 [.fork 3 7 [.fork 2 4 [.fork 4 5 [.leaf 456281864129484440973706235002517848883977]]]]]],.fork 4 8 [.fork 3 10 [.fork 4 10 [.fork 4 7 [.fork 2 3 [.fork 3 5 [.leaf 456281864129484440973706282251034481730961]]]]]]]]
private def T1_1 : Cert := .fork 8 9 [.fork 3 8 [.fork 4 8 [.fork 4 10 [.fork 3 10 [.fork 3 7 [.fork 2 4 [.fork 4 5 [.leaf 456276107999057847278953084020877044015410]]]]]],.fork 4 8 [.fork 3 10 [.fork 4 10 [.fork 4 7 [.fork 2 3 [.fork 3 5 [.leaf 456276107999057847278953131269393676862394]]]]]]],.fork 3 8 [.fork 4 8 [.fork 4 10 [.fork 3 10 [.fork 3 6 [.fork 2 4 [.fork 4 5 [.leaf 443635645576754093789955756315425859967512]]]]]],.fork 4 8 [.fork 3 10 [.fork 4 10 [.fork 4 6 [.fork 2 3 [.fork 3 5 [.leaf 443635645576754093789955614569875979248624]]]]]]]]
private def T1 : Cert := .fork 0 6 [.fork 0 7 [T1_0],.fork 0 7 [T1_1]]
def k1 : List Nat := [257, 258, 260, 513, 520, 528, 544, 576, 640, 27, 1061, 1472]
theorem c1 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k1) : Colorable Q :=
  fixed_color (fastSound 22 k1 (candidates k1) T1 (by decide +kernel)) g sk
private def T2 : Cert := .fork 0 6 [.fork 0 7 [.fork 3 8 [.fork 4 8 [.fork 5 8 []],.fork 4 8 [.fork 5 8 []]]],.fork 0 7 [.fork 3 8 [.fork 4 8 [.fork 5 8 []],.fork 4 8 [.fork 5 8 []]]]]
def k2 : List Nat := [257, 258, 260, 513, 520, 528, 544, 576, 640, 57, 1031, 1472]
theorem c2 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k2) : Colorable Q :=
  fixed_color (fastSound 22 k2 (candidates k2) T2 (by decide +kernel)) g sk
private def T3 : Cert := .fork 8 9 [.fork 9 10 []]
def k3 : List Nat := [257, 258, 260, 513, 520, 528, 544, 576, 640, 1038, 2160, 3456]
theorem c3 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k3) : Colorable Q :=
  fixed_color (fastSound 22 k3 (candidates k3) T3 (by decide +kernel)) g sk
private def T4_0 : Cert := .fork 6 8 [.fork 7 8 [.fork 8 9 [.fork 1 9 [.fork 2 9 [.fork 2 11 [.fork 3 11 [.fork 2 4 [.fork 2 5 [.fork 3 5 [.leaf 276907836558505400427552019528615688219141164]],.fork 3 4 [.fork 2 5 [.leaf 215750534809175412305591582714829637028328772]]]]]],.fork 2 9 [.fork 1 11 [.fork 3 11 [.fork 1 4 [.fork 1 5 [.fork 3 5 [.leaf 276907836558505400427552019528787735581324588]],.fork 3 4 [.fork 1 5 [.leaf 215750534809175412305591582715001684390512196]]]]]]]]],.fork 3 8 [.fork 8 9 [.fork 1 9 [.fork 2 9 [.fork 2 11 [.fork 3 11 [.fork 2 4 [.fork 3 4 [.fork 2 5 [.leaf 215750534809175410301403188626080797380708360]],.fork 2 5 [.fork 3 5 [.leaf 276907836558505398423363625439866848571520752]]]]]],.fork 2 9 [.fork 1 11 [.fork 3 11 [.fork 1 4 [.fork 3 4 [.fork 1 5 [.leaf 215750534809175410301403188626252844742891784]],.fork 1 5 [.fork 3 5 [.leaf 276907836558505398423363625440038895933704176]]]]]]]]]]
private def T4 : Cert := T4_0
def k4 : List Nat := [257, 258, 260, 513, 520, 528, 544, 576, 640, 1038, 2352, 3264]
theorem c4 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k4) : Colorable Q :=
  fixed_color (fastSound 22 k4 (candidates k4) T4 (by decide +kernel)) g sk
private def T5_0 : Cert := .fork 4 8 [.fork 5 10 [.fork 6 10 [.fork 1 5 [.fork 4 5 [.fork 1 6 [.fork 1 2 [.fork 3 6 [.leaf 557470308556418714182635891035308250492]]]],.fork 4 5 [.fork 1 2 [.leaf 344694971685317180207607343763750800961378490,.fork 0 1 [.fork 3 6 [.fork 0 7 [.leaf 1518257532164409898463729375343275128]]]]]]],.fork 0 10 [.fork 1 5 [.fork 4 5 [.fork 1 2 [.fork 1 6 [.fork 3 6 [.fork 0 7 [.leaf 1518257532163668714858061037368666844]]],.fork 2 4 [.leaf 4525975461375370892160186265583265232284]]],.fork 0 5 [.fork 1 6 [.fork 0 1 [.leaf 1550001047199730304968153632233994701068477]]]]]]]
private def T5_1 : Cert := .fork 4 8 [.fork 5 10 [.fork 6 10 [.fork 1 5 [.fork 3 5 [.fork 1 6 [.fork 1 2 [.fork 4 6 [.leaf 557481127211934778257732670591223532104]]]],.fork 3 5 [.fork 1 2 [.leaf 146806848131865228544765150564195397265460458,.fork 0 1 [.fork 4 6 [.fork 0 7 [.leaf 1518257532163668714858061037019452264]]]]]]],.fork 0 10 [.fork 1 5 [.fork 3 5 [.fork 1 2 [.fork 1 6 [.fork 4 6 [.fork 0 7 [.leaf 1518257532164409898463729375691376336]]],.fork 2 3 [.leaf 4361670294570795543808486508424627363024]]],.fork 0 5 [.fork 1 6 [.fork 0 1 [.leaf 1223490234418222715878505033151381113020720]]]]]]]
private def T5 : Cert := .fork 8 9 [.fork 9 10 [.fork 1 9 [.fork 3 8 [T5_0,T5_1]]]]
def k5 : List Nat := [257, 258, 260, 513, 520, 528, 544, 576, 640, 1050, 2148, 3456]
theorem c5 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k5) : Colorable Q :=
  fixed_color (fastSound 22 k5 (candidates k5) T5 (by decide +kernel)) g sk
private def T6 : Cert := .fork 3 8 [.fork 4 8 [.fork 8 9 [.fork 4 11 [.fork 3 11 [.fork 1 11 [.fork 2 9 [.fork 2 4 [.fork 3 5 [.fork 2 3 [.fork 0 2 [.leaf 1213327085099860541378358226736709139044902]]],.fork 4 5 [.fork 3 6 [.leaf 345857150799724502286459866095552939605927248]]]]]]]]],.fork 4 8 [.fork 8 9 [.fork 3 11 [.fork 4 11 [.fork 1 11 [.fork 2 9 [.fork 2 3 [.fork 4 5 [.fork 2 4 [.fork 0 2 [.leaf 1213327085099860541378358840966916292164082]]],.fork 3 5 [.fork 4 6 [.leaf 345857150799724502286459866095553027704845116]]]]]]]]]]
def k6 : List Nat := [257, 258, 260, 513, 520, 528, 544, 576, 640, 1050, 2400, 3204]
theorem c6 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k6) : Colorable Q :=
  fixed_color (fastSound 22 k6 (candidates k6) T6 (by decide +kernel)) g sk
private def T7 : Cert := .fork 3 8 [.fork 4 8 []]
def k7 : List Nat := [257, 258, 260, 513, 520, 528, 544, 576, 640, 1080, 2496, 3078]
theorem c7 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k7) : Colorable Q :=
  fixed_color (fastSound 22 k7 (candidates k7) T7 (by decide +kernel)) g sk
def models : List (List Nat) := [k0,k1,k2,k3,k4,k5,k6,k7]
theorem all_models : ∀ k ∈ models, ∀ Q : Family, EFLLeeg15.Lineair Q → Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k → Colorable Q := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun _ => c0,fun _ => c1,fun _ => c2,fun _ => c3,fun _ => c4,fun _ => c5,fun _ => c6,fun _ => c7,True.intro⟩
end EFLM29Three.B07N000

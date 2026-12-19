module
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.B13N000
open EFLM30Two EFLM30Two.Pivot EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def T0 : Cert := .fork 0 5 [.fork 0 6 [.fork 7 8 [.fork 8 9 [.fork 1 9 [.fork 2 9 []]],.fork 8 9 [.fork 1 9 [.fork 2 9 []]]]],.fork 0 6 [.fork 7 8 [.fork 8 9 [.fork 1 9 [.fork 2 9 []]],.fork 8 9 [.fork 1 9 [.fork 2 9 []]]]]]
def k0 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 281, 1031, 1376]
theorem c0 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k0) : Colorable Q :=
  fixed_color (fastSound 22 k0 (candidates k0) T0 (by decide +kernel)) g sk
private def T1_0 : Cert := .fork 0 5 [.fork 0 6 [.fork 1 9 [.fork 2 9 [.fork 8 9 [.fork 2 11 [.fork 8 11 [.fork 2 3 [.fork 2 4 [.fork 4 8 [.leaf 179485894365035821528714778999038378900613830]],.fork 2 4 [.fork 3 8 [.leaf 179207064818494364001901346060286254972761882]]]]]]],.fork 2 9 [.fork 8 9 [.fork 1 11 [.fork 8 11 [.fork 1 3 [.fork 1 4 [.fork 4 8 [.leaf 179485894365035821528714778999210426414284798]],.fork 1 4 [.fork 3 8 [.leaf 179207064818494364001901346060458302486432850]]]]]]]]],.fork 0 6 [.fork 1 9 [.fork 2 9 [.fork 8 9 [.fork 2 11 [.fork 8 11 [.fork 2 3 [.fork 2 4 [.fork 3 8 [.leaf 179207064784620455828083930479929189419313987]],.fork 2 4 [.fork 4 8 [.leaf 179473248146669126375162378414547520517584775]]]]]]],.fork 2 9 [.fork 8 9 [.fork 1 11 [.fork 8 11 [.fork 1 3 [.fork 1 4 [.fork 3 8 [.leaf 179207064784620455828083930480101236932984955]],.fork 1 4 [.fork 4 8 [.leaf 179473248146669126375162378414719568031255743]]]]]]]]]]
private def T1 : Cert := T1_0
def k1 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 1031, 2073, 3168]
theorem c1 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k1) : Colorable Q :=
  fixed_color (fastSound 22 k1 (candidates k1) T1 (by decide +kernel)) g sk
private def T2_0 : Cert := .fork 1 9 [.fork 2 9 [.fork 8 9 [.fork 8 10 [.fork 7 10 [.fork 11 12 [.fork 7 11 [.leaf 188098483156127365500764741247629618532973832]]],.fork 4 10 [.fork 8 11 [.fork 4 8 [.fork 3 6 [.leaf 1281058437357537929552243348261366916143801]]]]]],.fork 8 9 [.fork 2 10 [.fork 2 3 [.fork 4 10 [.fork 1 4 [.fork 1 7 [.fork 5 7 []],.fork 4 5 []]]]]]],.fork 2 9 [.fork 8 9 [.fork 1 11 [.fork 1 4 [.fork 3 11 [.fork 2 3 [.fork 2 7 [.fork 5 7 []],.fork 3 5 []]]]]]]]
private def T2_1 : Cert := .fork 2 6 [.fork 6 7 [.fork 1 5 [.fork 1 7 [.fork 1 9 [.fork 2 9 [.fork 2 7 [.leaf 351111100380526942987792475414958168639735928]]],.fork 2 7 [.fork 1 9 [.fork 2 9 [.leaf 159406371032760548372216016908752131937507346]]]],.fork 2 5 [.fork 1 2 [.fork 3 5 [.fork 2 7 [.fork 4 7 [.leaf 5206233399712854688630474873595795546409]]]]],.fork 2 5 [.fork 1 2 [.fork 3 5 [.fork 1 7 [.fork 3 7 [.leaf 5206240661346069964009530118097199671385]]]]]]],.fork 3 6 [.fork 2 3 [.fork 1 2 [.fork 2 10 [.fork 9 10 [.fork 4 10 [.fork 3 4 [.leaf 123991766927900243029971926074978520170]]]],.fork 1 5 [.fork 4 5 [.fork 3 4 [.leaf 879848130797158900720886010910231127626704]]]],.fork 2 5 [.fork 2 9 [.fork 3 11 [.fork 3 4 [.fork 1 7 [.leaf 711208384916858331576068810838103178401]]]]]]]]
private def T2_2 : Cert := .fork 1 9 [.fork 2 9 [.fork 8 9 [.fork 8 10 [.fork 7 10 [.fork 11 12 [.fork 7 11 [.leaf 278914193807877932476010076790781582310711824]]],.fork 4 10 [.fork 8 11 [.fork 4 8 [.fork 3 5 [.leaf 1281058437357537929553177593181169116610469]]]]]],.fork 8 9 [.fork 2 10 [.fork 2 3 [.fork 4 10 [.fork 1 4 [.fork 1 7 [.fork 6 7 []],.fork 4 6 []]]]]]],.fork 2 9 [.fork 8 9 [.fork 1 11 [.fork 1 4 [.fork 3 11 [.fork 2 3 [.fork 2 7 [.fork 6 7 []],.fork 3 6 []]]]]]]]
private def T2_3 : Cert := .fork 2 5 [.fork 5 7 [.fork 1 6 [.fork 1 7 [.fork 1 9 [.fork 2 9 [.fork 2 7 [.leaf 351111100380526942987792435489961549127564904]]],.fork 2 7 [.fork 1 9 [.fork 2 9 [.leaf 159406371032760548372215976983755659256866102]]]],.fork 2 6 [.fork 1 2 [.fork 3 6 [.fork 2 7 [.fork 4 7 [.leaf 5206233399712854689564719793016234035649]]]]],.fork 2 6 [.fork 1 2 [.fork 3 6 [.fork 1 7 [.fork 3 7 [.leaf 5206240661346069964943775037517638160625]]]]]]],.fork 3 5 [.fork 2 3 [.fork 1 2 [.fork 2 10 [.fork 9 10 [.fork 4 10 [.fork 3 4 [.leaf 123991766927900243548996880856096818722]]]],.fork 1 6 [.fork 4 6 [.fork 3 4 [.leaf 879848130797158900720878025910930718237264]]]],.fork 2 6 [.fork 2 9 [.fork 3 11 [.fork 3 4 [.fork 1 7 [.leaf 711208384916858331679873800852647293789]]]]]]]]
private def T2_4 : Cert := .fork 0 5 [.fork 0 6 [.fork 1 6 [T2_0,T2_1,.fork 2 6 [.fork 4 6 [.fork 1 4 [.fork 1 2 [.fork 1 11 [.fork 9 11 [.fork 9 10 [.fork 2 10 [.leaf 61670906517688113307428860536455240051]]]],.fork 2 5 [.fork 3 5 [.fork 3 4 [.leaf 728094323185685349631166312710625346851771]]]],.fork 1 5 [.fork 1 9 [.fork 4 10 [.fork 3 4 [.fork 2 7 [.leaf 716521736082180648009144119701316022865]]]]]]]]]],.fork 0 6 [.fork 1 5 [T2_2,T2_3,.fork 2 5 [.fork 4 5 [.fork 1 4 [.fork 1 2 [.fork 1 11 [.fork 9 11 [.fork 9 10 [.fork 2 10 [.leaf 61670906517688112580793922926660876251]]]],.fork 2 6 [.fork 3 6 [.fork 3 4 [.leaf 728094323185685349631166312710635135620423]]]],.fork 1 6 [.fork 1 9 [.fork 4 10 [.fork 3 4 [.fork 2 7 [.leaf 716521736082180648112949109715860138253]]]]]]]]]]]
private def T2 : Cert := T2_4
def k2 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 1035, 2069, 3168]
theorem c2 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k2) : Colorable Q :=
  fixed_color (fastSound 22 k2 (candidates k2) T2 (by decide +kernel)) g sk
private def T3_0 : Cert := .fork 2 4 [.fork 2 5 [.fork 1 5 [.fork 1 4 [.fork 4 6 [.fork 3 6 [.fork 4 8 [.fork 5 10 [.leaf 431767897035381642333864365730873082028]]]],.fork 4 6 [.fork 3 6 [.fork 3 5 [.leaf 738869432535250024072689843978952956106911]]]],.fork 5 6 [.fork 5 8 [.fork 9 10 [.fork 8 9 [.fork 4 10 [.leaf 10329480590827135484808354124343079539000]]]]]]],.fork 2 3 [.fork 1 4 [.fork 3 4 [.fork 4 10 [.fork 9 10 [.fork 5 10 [.fork 1 5 [.leaf 123991801100549050623857856419864549584]]]],.fork 3 6 [.fork 5 6 [.fork 1 5 [.fork 3 8 [.leaf 388327152084623834543952433689793096078]]]]],.fork 4 6 [.fork 4 8 [.fork 9 10 [.fork 8 9 [.fork 5 10 [.leaf 10329480590827135484768429127792030826832]]]]]]]]
private def T3 : Cert := .fork 0 2 [.fork 0 6 [.fork 2 9 [T3_0]]]
def k3 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 1035, 2097, 3140]
theorem c3 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k3) : Colorable Q :=
  fixed_color (fastSound 22 k3 (candidates k3) T3 (by decide +kernel)) g sk
private def T4 : Cert := .fork 0 1 [.fork 0 2 []]
def k4 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 1049, 2145, 3078]
theorem c4 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k4) : Colorable Q :=
  fixed_color (fastSound 22 k4 (candidates k4) T4 (by decide +kernel)) g sk
private def T5 : Cert := .fork 0 8 [.fork 7 8 []]
def k5 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 1304, 2400, 3078]
theorem c5 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k5) : Colorable Q :=
  fixed_color (fastSound 22 k5 (candidates k5) T5 (by decide +kernel)) g sk
private def T6 : Cert := .fork 1 9 [.fork 2 9 []]
def k6 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 3078, 5144, 6240]
theorem c6 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k6) : Colorable Q :=
  fixed_color (fastSound 22 k6 (candidates k6) T6 (by decide +kernel)) g sk
private def T7 : Cert := .fork 9 10 [.fork 9 11 [.fork 1 9 [.fork 0 10 [.fork 6 10 [.fork 0 11 [.fork 7 11 [.fork 7 12 [.leaf 91024036062919994431117087703370480280534733426145]],.fork 4 11 [.fork 0 12 [.leaf 522172864114596292360003031028346651463866821867081]]]],.fork 5 10 [.fork 0 11 [.fork 7 11 [.fork 7 12 [.leaf 1176180808990194978323364652174002976143858894932193]],.fork 4 11 [.fork 0 12 [.leaf 516315427131561485625961497125281341997328662095801]]]]]]]]
def k7 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 3082, 5140, 6240]
theorem c7 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k7) : Colorable Q :=
  fixed_color (fastSound 22 k7 (candidates k7) T7 (by decide +kernel)) g sk
def models : List (List Nat) := [k0,k1,k2,k3,k4,k5,k6,k7]
theorem all_models : ∀ k ∈ models, ∀ Q : Family, EFLLeeg15.Lineair Q → Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k → Colorable Q := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun _ => c0,fun _ => c1,fun _ => c2,fun _ => c3,fun _ => c4,fun _ => c5,fun _ => c6,fun _ => c7,True.intro⟩
end EFLM29Three.B13N000

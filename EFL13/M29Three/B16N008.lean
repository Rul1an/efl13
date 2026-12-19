module
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.B16N008
open EFLM30Two EFLM30Two.Pivot EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def T8_0 : Cert := .fork 6 10 [.fork 0 10 [.fork 9 10 [.fork 8 9 [.fork 2 9 [.fork 6 11 [.fork 6 7 [.fork 5 6 [.fork 3 8 [.leaf 769990237872104119465816506852400637676627]]]]]]],.fork 8 10 [.fork 0 8 [.fork 0 11 [.fork 0 4 [.fork 6 11 [.fork 3 7 [.leaf 36775689387592887233896901691504049550]]]],.fork 0 2 [.fork 0 3 [.fork 6 11 [.fork 2 5 [.leaf 273285924350127094589020919525434584439]]],.fork 0 3 [.fork 6 11 [.fork 3 7 [.leaf 625222948392670071170180737464658467213]]]]]]],.fork 9 10 [.fork 8 9 [.fork 2 9 [.fork 0 10 [.fork 6 11 [.fork 0 11 [.fork 0 2 [.leaf 217782371868967214307773905011199207856766527]]]]]]]]
private def T8_1 : Cert := .fork 0 10 [.fork 6 10 [.fork 9 10 [.fork 8 9 [.fork 2 9 [.fork 0 11 [.fork 0 7 [.fork 0 5 [.fork 3 8 [.leaf 1711669813150888486077679025230114196250819]]]]]]],.fork 8 10 [.fork 6 8 [.fork 6 11 [.fork 4 6 [.fork 0 11 [.fork 3 7 [.leaf 33007412700515233769618407810832172926]]]],.fork 2 6 [.fork 3 6 [.fork 0 11 [.fork 2 5 [.leaf 265957856043599430676798947805244960004]]],.fork 3 6 [.fork 0 11 [.fork 0 7 [.leaf 8973722577308472006041458036861508032701]]]]]]],.fork 9 10 [.fork 8 9 [.fork 2 9 [.fork 4 10 [.fork 0 11 [.fork 6 11 [.fork 2 6 [.leaf 296247014535979980614326430483603829068436546]]]]]]]]
private def T8 : Cert := .fork 0 1 [.fork 1 6 [T8_0],.fork 1 5 [T8_1]]
def k8 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 1038, 2322, 3232]
theorem c8 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k8) : Colorable Q :=
  fixed_color (fastSound 22 k8 (candidates k8) T8 (by decide +kernel)) g sk
private def T9_0 : Cert := .fork 0 5 [.fork 0 8 [.fork 3 8 [.fork 4 8 [.fork 3 11 [.fork 1 11 [.fork 1 2 [.fork 1 10 [.leaf 14581722423630396674811587657397656397837830],.leaf 18913362218582554088994337514550744872232790]]]],.fork 1 8 [.fork 3 11 [.fork 4 11 [.fork 1 2 [.fork 1 10 [.leaf 14581722423630396674811600215803907499217954],.leaf 18913362218582554092206400684499064954094751]]]]]],.fork 0 1 [.fork 3 8 [.fork 4 8 [.fork 3 11 [.fork 4 11 [.fork 4 7 [.fork 1 4 [.leaf 5435900195655788586535337629132421960125]]]]],.fork 4 8 [.fork 4 11 [.fork 3 11 [.fork 3 7 [.fork 1 3 [.leaf 5435900195655788586519367630512025301209]]]]]]]]
private def T9 : Cert := .fork 9 11 [.fork 2 9 [.fork 7 9 [T9_0]]]
def k9 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 1049, 2181, 3360]
theorem c9 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k9) : Colorable Q :=
  fixed_color (fastSound 22 k9 (candidates k9) T9 (by decide +kernel)) g sk
private def T10 : Cert := .fork 9 11 []
def k10 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 3084, 5168, 6528]
theorem c10 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k10) : Colorable Q :=
  fixed_color (fastSound 22 k10 (candidates k10) T10 (by decide +kernel)) g sk
private def T11 : Cert := .fork 9 10 [.fork 9 11 [.fork 2 9 [.fork 0 10 [.fork 5 10 [.fork 0 11 [.fork 1 11 [.fork 0 12 [.leaf 6267271634085666813353852076158605116518772235787]]]],.fork 1 10 [.fork 6 11 [.fork 0 11 [.fork 0 12 [.fork 1 12 []]]]]]]]]
def k11 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 3084, 5264, 6432]
theorem c11 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k11) : Colorable Q :=
  fixed_color (fastSound 22 k11 (candidates k11) T11 (by decide +kernel)) g sk
def models : List (List Nat) := [k8,k9,k10,k11]
theorem all_models : ∀ k ∈ models, ∀ Q : Family, EFLLeeg15.Lineair Q → Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k → Colorable Q := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun _ => c8,fun _ => c9,fun _ => c10,fun _ => c11,True.intro⟩
end EFLM29Three.B16N008

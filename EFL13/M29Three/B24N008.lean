module
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.B24N008
open EFLM30Two EFLM30Two.Pivot EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def T8_0 : Cert := .fork 6 7 [.fork 2 6 [.fork 3 6 [.fork 2 4 [.fork 2 5 [.fork 0 5 [.fork 5 7 [.fork 3 8 [.leaf 451337728423595964434830513373138947315]]]],.fork 2 5 [.fork 0 5 [.fork 5 7 [.leaf 15952017896559393842196879196083293519207005]]]]],.fork 0 6 [.fork 3 11 [.fork 0 11 [.fork 7 11 [.fork 9 10 [.fork 4 9 [.leaf 1886804374986160763521377298978285390104302]]]]]]],.fork 2 6 [.fork 3 6 [.fork 0 4 [.fork 2 4 [.fork 2 5 [.fork 4 7 [.fork 3 8 [.leaf 451337728423595964466770510613931721643]]]],.fork 2 4 [.fork 2 5 [.fork 4 7 [.leaf 15952017896559393842196878581852577350102633]]]]],.fork 0 6 [.fork 3 11 [.fork 0 11 [.fork 7 11 [.fork 9 10 [.fork 5 9 [.leaf 1889418986523281119010466399650637309220634]]]]]]]]
private def T8 : Cert := .fork 1 6 [.fork 1 9 [.fork 9 10 [.fork 7 11 [.fork 3 11 [.fork 2 11 [.fork 8 10 [.fork 4 7 [.fork 5 7 [.fork 3 8 [.leaf 16816988163857736626539787448921654512938717]],.fork 5 7 [.leaf 585399969404508505188483024705775801094141437157]]]]]]]],.fork 0 1 [T8_0]]
def k8 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 142, 2098, 2880]
theorem c8 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k8) : Colorable Q :=
  fixed_color (fastSound 22 k8 (candidates k8) T8 (by decide +kernel)) g sk
private def T9_0 : Cert := .fork 2 4 [.fork 2 5 [.fork 3 4 [.fork 3 5 [.fork 4 7 [.fork 5 7 [.fork 6 7 [.fork 0 6 [.fork 0 9 [.leaf 526627669178905186328200155988184787542]]]]]],.fork 4 7 [.fork 5 7 [.fork 3 5 [.fork 3 11 [.fork 3 6 [.fork 0 6 [.fork 0 8 [.fork 9 10 [.leaf 2762966484839426566825094516295660716]]]]]]]]]],.fork 3 4 [.fork 4 7 [.fork 5 7 [.fork 2 5 [.fork 3 5 [.fork 2 6 [.fork 0 6 [.fork 0 9 [.leaf 526640939140069885720496267177185090299]]]]]]],.fork 4 6 [.fork 5 7 [.fork 2 5 [.fork 3 5 [.fork 2 6 [.fork 0 6 [.fork 0 9 [.leaf 526640939140069885720496267039196650294]]]],.fork 0 5 [.fork 3 11 [.fork 3 6 [.fork 0 6 [.fork 0 9 [.leaf 283660014534916092346310243080133017]]]]]]]]]]
private def T9_1 : Cert := .fork 3 4 [.fork 4 7 [.fork 2 5 [.fork 5 7 [.fork 3 5 [.fork 6 7 [.fork 0 6 [.fork 0 9 [.leaf 526627669178905186432005147784922674574]]]]],.fork 3 5 [.fork 2 6 [.fork 0 6 [.fork 5 6 [.fork 0 9 [.leaf 526640939140069885824301258830532950434]]]]]]],.fork 4 6 [.fork 2 5 [.fork 3 5 [.fork 5 7 [.fork 3 11 [.fork 3 6 [.fork 0 6 [.fork 0 8 [.fork 9 10 [.leaf 2762966484839444109868599754568424380]]]]]]],.fork 3 5 [.fork 2 6 [.fork 0 6 [.fork 5 7 [.fork 0 9 [.leaf 526640939140069885824301258841007183099]]]]]]]]
private def T9 : Cert := .fork 1 4 [.fork 1 5 [T9_0],.fork 0 1 [.fork 2 4 [T9_1,.fork 2 5 [.fork 4 7 [.fork 0 4 [.fork 5 7 [.fork 3 5 [.fork 3 11 [.fork 3 6 [.fork 0 6 [.fork 0 9 [.leaf 283660016163318403457640022836790723]]]]]]]]]]]]
def k9 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 142, 2352, 2626]
theorem c9 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k9) : Colorable Q :=
  fixed_color (fastSound 22 k9 (candidates k9) T9 (by decide +kernel)) g sk
private def T10_0 : Cert := .fork 1 6 [.fork 1 9 [.fork 9 10 [.fork 7 11 [.fork 10 11 []]]],.fork 0 1 [.fork 6 7 [.fork 3 6 [.fork 4 6 [.fork 4 9 [.fork 3 9 [.fork 7 9 [.fork 3 11 [.fork 7 11 []]]]]],.fork 0 6 [.fork 3 9 [.fork 4 9 [.fork 7 9 [.fork 3 11 [.fork 2 3 [.fork 0 2 [.leaf 1822040954355285414929223708668549362]]]]]]]],.fork 3 6 [.fork 2 6 [.fork 3 11 [.fork 2 3 [.fork 0 2 [.leaf 3263110904946778638078843168991222764146193717]]]],.fork 0 6 [.fork 4 11 [.fork 2 4 [.fork 0 2 [.leaf 3263110904949610572997289638782898546287702861]]]]]]]]
private def T10 : Cert := T10_0
def k10 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 154, 2086, 2880]
theorem c10 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k10) : Colorable Q :=
  fixed_color (fastSound 22 k10 (candidates k10) T10 (by decide +kernel)) g sk
private def T11 : Cert := .fork 9 10 [.fork 10 11 []]
def k11 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 2076, 4320, 6912]
theorem c11 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k11) : Colorable Q :=
  fixed_color (fastSound 22 k11 (candidates k11) T11 (by decide +kernel)) g sk
private def T12 : Cert := .fork 10 12 [.fork 2 7 [.fork 7 11 [.fork 8 10 [.fork 8 11 [.fork 2 8 [.fork 3 8 []]]]],.fork 2 8 [.fork 1 2 [.fork 5 11 [.fork 1 11 [.fork 3 7 [.fork 4 7 []]]]]]]]
def k12 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 2076, 4512, 6720]
theorem c12 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k12) : Colorable Q :=
  fixed_color (fastSound 22 k12 (candidates k12) T12 (by decide +kernel)) g sk
private def T13 : Cert := .fork 10 11 [.fork 7 10 [.fork 8 10 []]]
def k13 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 2076, 4704, 6528]
theorem c13 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k13) : Colorable Q :=
  fixed_color (fastSound 22 k13 (candidates k13) T13 (by decide +kernel)) g sk
private def T14 : Cert := .fork 10 12 [.fork 7 10 [.fork 9 10 [.fork 7 11 [.fork 2 7 [.fork 3 7 []]]],.fork 8 10 [.fork 5 11 [.fork 1 11 [.fork 3 9 [.fork 4 9 [.fork 3 12 [.fork 0 12 [.leaf 52531299770510981738971545585497853041093910440]]],.fork 0 9 [.fork 4 12 [.fork 0 12 [.leaf 26862308861424188552673759116700231893728676192]]]]],.fork 0 11 [.fork 3 9 [.fork 4 9 [.fork 3 12 [.fork 1 12 [.leaf 223516344119197280103025108110621630906539537523]]],.fork 1 9 [.fork 4 12 [.fork 1 12 [.leaf 478277148447157513885125767856137160940230408183]]]]]]]]]
def k14 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 2076, 4768, 6464]
theorem c14 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k14) : Colorable Q :=
  fixed_color (fastSound 22 k14 (candidates k14) T14 (by decide +kernel)) g sk
private def T15 : Cert := .fork 9 10 [.fork 7 10 [.fork 8 10 []]]
def k15 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 2076, 4992, 6240]
theorem c15 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k15) : Colorable Q :=
  fixed_color (fastSound 22 k15 (candidates k15) T15 (by decide +kernel)) g sk
def models : List (List Nat) := [k8,k9,k10,k11,k12,k13,k14,k15]
theorem all_models : ∀ k ∈ models, ∀ Q : Family, EFLLeeg15.Lineair Q → Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k → Colorable Q := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun _ => c8,fun _ => c9,fun _ => c10,fun _ => c11,fun _ => c12,fun _ => c13,fun _ => c14,fun _ => c15,True.intro⟩
end EFLM29Three.B24N008

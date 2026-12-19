module
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.B05N000
open EFLM30Two EFLM30Two.Pivot EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def T0 : Cert := .fork 0 6 [.fork 0 7 [.fork 8 9 [.fork 9 10 [.fork 1 10 [.fork 2 10 []]],.fork 9 10 [.fork 1 10 [.fork 2 10 []]]]],.fork 0 7 [.fork 8 9 [.fork 9 10 [.fork 1 10 [.fork 2 10 []]],.fork 9 10 [.fork 1 10 [.fork 2 10 []]]]]]
def k0 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 15, 1073, 1472]
theorem c0 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k0) : Colorable Q :=
  fixed_color (fastSound 22 k0 (candidates k0) T0 (by decide +kernel)) g sk
private def T1 : Cert := .fork 8 9 [.fork 9 10 []]
def k1 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 1038, 2160, 3456]
theorem c1 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k1) : Colorable Q :=
  fixed_color (fastSound 22 k1 (candidates k1) T1 (by decide +kernel)) g sk
private def T2 : Cert := .fork 9 11 [.fork 8 9 [.fork 1 11 [.fork 2 11 []]]]
def k2 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 1038, 2352, 3264]
theorem c2 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k2) : Colorable Q :=
  fixed_color (fastSound 22 k2 (candidates k2) T2 (by decide +kernel)) g sk
def models : List (List Nat) := [k0,k1,k2]
theorem all_models : ∀ k ∈ models, ∀ Q : Family, EFLLeeg15.Lineair Q → Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k → Colorable Q := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun _ => c0,fun _ => c1,fun _ => c2,True.intro⟩
end EFLM29Three.B05N000

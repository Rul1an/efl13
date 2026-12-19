module
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.B20N000
open EFLM30Two EFLM30Two.Pivot EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def T0 : Cert := .fork 1 10 [.fork 1 11 [.fork 1 5 [.fork 1 6 []]]]
def k0 : List Nat := [257, 514, 1025, 1028, 1032, 1040, 1056, 1088, 1152, 30, 2272, 3840]
theorem c0 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k0) : Colorable Q :=
  fixed_color (fastSound 22 k0 (candidates k0) T0 (by decide +kernel)) g sk
private def T1 : Cert := .fork 1 10 [.fork 1 2 [.fork 1 3 [.fork 1 4 []],.fork 1 3 [.fork 1 4 []]]]
def k1 : List Nat := [257, 514, 1025, 1028, 1032, 1040, 1056, 1088, 1152, 60, 2242, 3840]
theorem c1 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k1) : Colorable Q :=
  fixed_color (fastSound 22 k1 (candidates k1) T1 (by decide +kernel)) g sk
def models : List (List Nat) := [k0,k1]
theorem all_models : ∀ k ∈ models, ∀ Q : Family, EFLLeeg15.Lineair Q → Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k → Colorable Q := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun _ => c0,fun _ => c1,True.intro⟩
end EFLM29Three.B20N000

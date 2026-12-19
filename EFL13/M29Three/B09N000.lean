module
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.B09N000
open EFLM30Two EFLM30Two.Pivot EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def T0 : Cert := .fork 1 9 [.fork 1 4 [.fork 1 5 [.fork 1 6 []],.fork 1 5 [.fork 1 6 []]]]
def k0 : List Nat := [129, 258, 513, 516, 520, 528, 544, 576, 640, 1038, 2160, 3840]
theorem c0 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k0) : Colorable Q :=
  fixed_color (fastSound 22 k0 (candidates k0) T0 (by decide +kernel)) g sk
def models : List (List Nat) := [k0]
theorem all_models : ∀ k ∈ models, ∀ Q : Family, EFLLeeg15.Lineair Q → Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k → Colorable Q := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun _ => c0,True.intro⟩
end EFLM29Three.B09N000

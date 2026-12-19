module
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.B18N000
open EFLM30Two EFLM30Two.Pivot EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def T0 : Cert := .fork 9 10 [.fork 2 11 [.fork 3 11 [.fork 4 11 []],.fork 3 11 [.fork 4 11 []]]]
def k0 : List Nat := [513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 60, 2496, 3075]
theorem c0 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k0) : Colorable Q :=
  fixed_color (fastSound 22 k0 (candidates k0) T0 (by decide +kernel)) g sk
def models : List (List Nat) := [k0]
theorem all_models : ∀ k ∈ models, ∀ Q : Family, EFLLeeg15.Lineair Q → Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k → Colorable Q := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun _ => c0,True.intro⟩
end EFLM29Three.B18N000

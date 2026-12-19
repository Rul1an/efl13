module
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.B23N016
open EFLM30Two EFLM30Two.Pivot EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def T16 : Cert := .fork 2 10 [.fork 10 12 [.fork 8 10 [.fork 0 12 [.fork 3 12 []]]],.fork 10 11 [.fork 0 10 [.fork 5 11 [.fork 6 11 []]]]]
def k16 : List Nat := [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152, 2073, 4448, 6276]
theorem c16 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k16) : Colorable Q :=
  fixed_color (fastSound 22 k16 (candidates k16) T16 (by decide +kernel)) g sk
def models : List (List Nat) := [k16]
theorem all_models : ∀ k ∈ models, ∀ Q : Family, EFLLeeg15.Lineair Q → Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k → Colorable Q := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun _ => c16,True.intro⟩
end EFLM29Three.B23N016

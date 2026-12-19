module
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.B27N016
open EFLM30Two EFLM30Two.Pivot EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def T16 : Cert := .fork 0 11 [.fork 11 12 []]
def k16 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 2112, 2176, 2304, 120, 4103, 4992]
theorem c16 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k16) : Colorable Q :=
  fixed_color (fastSound 22 k16 (candidates k16) T16 (by decide +kernel)) g sk
private def T17 : Cert := .fork 3 12 [.fork 4 12 []]
def k17 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 2112, 2176, 2304, 120, 4227, 4868]
theorem c17 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k17) : Colorable Q :=
  fixed_color (fastSound 22 k17 (candidates k17) T17 (by decide +kernel)) g sk
def models : List (List Nat) := [k16,k17]
theorem all_models : ∀ k ∈ models, ∀ Q : Family, EFLLeeg15.Lineair Q → Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k → Colorable Q := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun _ => c16,fun _ => c17,True.intro⟩
end EFLM29Three.B27N016

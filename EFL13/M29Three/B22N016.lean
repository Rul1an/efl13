module
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.B22N016
open EFLM30Two EFLM30Two.Pivot EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def T16 : Cert := .fork 1 10 [.fork 2 10 []]
def k16 : List Nat := [257, 514, 516, 1025, 1032, 1040, 1056, 1088, 1152, 2104, 4358, 6336]
theorem c16 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k16) : Colorable Q :=
  fixed_color (fastSound 22 k16 (candidates k16) T16 (by decide +kernel)) g sk
private def T17 : Cert := .fork 10 12 [.fork 3 12 [.fork 4 12 []]]
def k17 : List Nat := [257, 514, 516, 1025, 1032, 1040, 1056, 1088, 1152, 2104, 4418, 6276]
theorem c17 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k17) : Colorable Q :=
  fixed_color (fastSound 22 k17 (candidates k17) T17 (by decide +kernel)) g sk
private def T18 : Cert := .fork 1 10 [.fork 2 10 []]
def k18 : List Nat := [257, 514, 516, 1025, 1032, 1040, 1056, 1088, 1152, 2104, 4544, 6150]
theorem c18 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k18) : Colorable Q :=
  fixed_color (fastSound 22 k18 (candidates k18) T18 (by decide +kernel)) g sk
def models : List (List Nat) := [k16,k17,k18]
theorem all_models : ∀ k ∈ models, ∀ Q : Family, EFLLeeg15.Lineair Q → Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k → Colorable Q := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun _ => c16,fun _ => c17,fun _ => c18,True.intro⟩
end EFLM29Three.B22N016

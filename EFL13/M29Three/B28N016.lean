module
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.B28N016
open EFLM30Two EFLM30Two.Pivot EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def T16 : Cert := .fork 3 12 [.fork 1 12 [.fork 2 12 []]]
def k16 : List Nat := [257, 514, 1028, 2049, 2056, 2064, 2080, 2112, 2176, 270, 4208, 5760]
theorem c16 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k16) : Colorable Q :=
  fixed_color (fastSound 22 k16 (candidates k16) T16 (by decide +kernel)) g sk
private def T17 : Cert := .fork 3 12 [.fork 1 12 [.fork 2 12 []]]
def k17 : List Nat := [257, 514, 1028, 2049, 2056, 2064, 2080, 2112, 2176, 270, 4656, 5312]
theorem c17 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k17) : Colorable Q :=
  fixed_color (fastSound 22 k17 (candidates k17) T17 (by decide +kernel)) g sk
private def T18 : Cert := .fork 3 12 [.fork 4 12 []]
def k18 : List Nat := [257, 514, 1028, 2049, 2056, 2064, 2080, 2112, 2176, 282, 4196, 5760]
theorem c18 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k18) : Colorable Q :=
  fixed_color (fastSound 22 k18 (candidates k18) T18 (by decide +kernel)) g sk
private def T19 : Cert := .fork 3 12 [.fork 4 12 []]
def k19 : List Nat := [257, 514, 1028, 2049, 2056, 2064, 2080, 2112, 2176, 312, 4166, 5760]
theorem c19 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k19) : Colorable Q :=
  fixed_color (fastSound 22 k19 (candidates k19) T19 (by decide +kernel)) g sk
def models : List (List Nat) := [k16,k17,k18,k19]
theorem all_models : ∀ k ∈ models, ∀ Q : Family, EFLLeeg15.Lineair Q → Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k → Colorable Q := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun _ => c16,fun _ => c17,fun _ => c18,fun _ => c19,True.intro⟩
end EFLM29Three.B28N016

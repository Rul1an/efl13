module
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.B25N000
open EFLM30Two EFLM30Two.Pivot EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def T0 : Cert := .fork 0 6 [.fork 0 8 []]
def k0 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 15, 2097, 2880]
theorem c0 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k0) : Colorable Q :=
  fixed_color (fastSound 22 k0 (candidates k0) T0 (by decide +kernel)) g sk
private def T1 : Cert := .fork 0 4 [.fork 0 5 []]
def k1 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 15, 2160, 2817]
theorem c1 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k1) : Colorable Q :=
  fixed_color (fastSound 22 k1 (candidates k1) T1 (by decide +kernel)) g sk
private def T2 : Cert := .fork 0 5 [.fork 0 6 []]
def k2 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 15, 2321, 2656]
theorem c2 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k2) : Colorable Q :=
  fixed_color (fastSound 22 k2 (candidates k2) T2 (by decide +kernel)) g sk
private def T3 : Cert := .fork 0 6 [.fork 0 8 []]
def k3 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 27, 2085, 2880]
theorem c3 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k3) : Colorable Q :=
  fixed_color (fastSound 22 k3 (candidates k3) T3 (by decide +kernel)) g sk
private def T4 : Cert := .fork 0 2 [.fork 0 5 []]
def k4 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 27, 2148, 2817]
theorem c4 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k4) : Colorable Q :=
  fixed_color (fastSound 22 k4 (candidates k4) T4 (by decide +kernel)) g sk
private def T5 : Cert := .fork 0 6 [.fork 0 8 []]
def k5 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 57, 2055, 2880]
theorem c5 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k5) : Colorable Q :=
  fixed_color (fastSound 22 k5 (candidates k5) T5 (by decide +kernel)) g sk
private def T6 : Cert := .fork 10 11 []
def k6 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 2062, 4208, 6912]
theorem c6 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k6) : Colorable Q :=
  fixed_color (fastSound 22 k6 (candidates k6) T6 (by decide +kernel)) g sk
private def T7 : Cert := .fork 10 11 [.fork 2 10 [.fork 1 10 [.fork 0 11 [.fork 5 11 [.fork 1 4 [.fork 2 4 [.fork 3 4 [.fork 1 5 [.leaf 1816590298790422245818057034783574582664607]]],.fork 2 4 [.fork 3 4 [.fork 2 5 [.leaf 95162241047518493022949153949116538185522]]]]],.fork 4 11 [.fork 1 4 [.fork 2 4 [.fork 0 2 [.fork 3 4 [.fork 0 9 []]]],.fork 0 1 [.fork 2 4 [.fork 3 4 [.fork 1 5 [.leaf 94644370795512284980930052452662340122726]]]]]]]]]]
def k7 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 2062, 4400, 6720]
theorem c7 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k7) : Colorable Q :=
  fixed_color (fastSound 22 k7 (candidates k7) T7 (by decide +kernel)) g sk
def models : List (List Nat) := [k0,k1,k2,k3,k4,k5,k6,k7]
theorem all_models : ∀ k ∈ models, ∀ Q : Family, EFLLeeg15.Lineair Q → Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k → Colorable Q := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun _ => c0,fun _ => c1,fun _ => c2,fun _ => c3,fun _ => c4,fun _ => c5,fun _ => c6,fun _ => c7,True.intro⟩
end EFLM29Three.B25N000

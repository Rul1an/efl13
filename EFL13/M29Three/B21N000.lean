module
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.B21N000
open EFLM30Two EFLM30Two.Pivot EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def T0 : Cert := .fork 0 6 [.fork 0 7 []]
def k0 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 15, 2097, 2496]
theorem c0 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k0) : Colorable Q :=
  fixed_color (fastSound 22 k0 (candidates k0) T0 (by decide +kernel)) g sk
private def T1 : Cert := .fork 0 6 [.fork 0 7 []]
def k1 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 29, 2083, 2496]
theorem c1 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k1) : Colorable Q :=
  fixed_color (fastSound 22 k1 (candidates k1) T1 (by decide +kernel)) g sk
private def T2 : Cert := .fork 0 7 [.fork 0 1 [.fork 8 10 [.fork 10 11 [.fork 2 11 [.fork 3 11 []]],.fork 9 10 [.fork 2 11 [.fork 3 11 []]]]]]
def k2 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 29, 2145, 2434]
theorem c2 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k2) : Colorable Q :=
  fixed_color (fastSound 22 k2 (candidates k2) T2 (by decide +kernel)) g sk
private def T3 : Cert := .fork 8 10 [.fork 1 12 [.fork 1 4 [.fork 1 5 []]],.fork 10 11 [.fork 1 10 [.fork 4 11 [.fork 5 11 []]]]]
def k3 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 2062, 4208, 6528]
theorem c3 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k3) : Colorable Q :=
  fixed_color (fastSound 22 k3 (candidates k3) T3 (by decide +kernel)) g sk
private def T4 : Cert := .fork 4 11 [.fork 5 11 [.fork 8 11 [.fork 9 10 [.fork 0 10 [.fork 1 12 []]]]],.fork 5 11 [.fork 8 11 [.fork 9 10 [.fork 0 10 [.fork 1 12 []]]]]]
def k4 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 2062, 4400, 6336]
theorem c4 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k4) : Colorable Q :=
  fixed_color (fastSound 22 k4 (candidates k4) T4 (by decide +kernel)) g sk
private def T5 : Cert := .fork 1 10 [.fork 8 10 [.fork 10 11 []]]
def k5 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 2076, 4320, 6402]
theorem c5 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k5) : Colorable Q :=
  fixed_color (fastSound 22 k5 (candidates k5) T5 (by decide +kernel)) g sk
private def T6 : Cert := .fork 1 10 [.fork 1 11 [],.fork 0 10 [.fork 8 10 [.fork 8 11 []]]]
def k6 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 2076, 4386, 6336]
theorem c6 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k6) : Colorable Q :=
  fixed_color (fastSound 22 k6 (candidates k6) T6 (by decide +kernel)) g sk
def models : List (List Nat) := [k0,k1,k2,k3,k4,k5,k6]
theorem all_models : ∀ k ∈ models, ∀ Q : Family, EFLLeeg15.Lineair Q → Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k → Colorable Q := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun _ => c0,fun _ => c1,fun _ => c2,fun _ => c3,fun _ => c4,fun _ => c5,fun _ => c6,True.intro⟩
end EFLM29Three.B21N000

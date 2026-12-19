module
public import EFL13.M30Two.Fast
@[expose] public section
namespace EFLM29Three.B24N016
open EFLM30Two EFLM30Two.Pivot EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def T16 : Cert := .fork 10 12 []
def k16 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 2104, 4292, 6912]
theorem c16 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k16) : Colorable Q :=
  fixed_color (fastSound 22 k16 (candidates k16) T16 (by decide +kernel)) g sk
private def T17 : Cert := .fork 10 12 []
def k17 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 2104, 4484, 6720]
theorem c17 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k17) : Colorable Q :=
  fixed_color (fastSound 22 k17 (candidates k17) T17 (by decide +kernel)) g sk
private def T18 : Cert := .fork 10 11 [.fork 2 10 [.fork 7 10 [.fork 7 8 [.fork 4 7 [.fork 5 7 []]]]]]
def k18 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 2188, 4400, 6720]
theorem c18 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k18) : Colorable Q :=
  fixed_color (fastSound 22 k18 (candidates k18) T18 (by decide +kernel)) g sk
private def T19_0 : Cert := .fork 2 10 [.fork 8 11 [.fork 4 11 [.fork 9 11 [.fork 7 10 [.fork 4 7 [.fork 5 8 [.fork 6 8 [.fork 1 7 [.fork 5 9 [.fork 1 5 [.fork 3 9 [.leaf 395153848195927069587592460251815947543]]]]]],.fork 6 8 [.fork 5 8 [.fork 1 7 [.fork 6 9 [.fork 1 6 [.fork 3 9 [.leaf 395153848195926946786288068714342650675]]]]]]]]]]],.fork 7 12 [.fork 0 12 [.fork 4 7 [.fork 3 4 [.fork 4 11 [.fork 2 4 [.fork 1 11 [.leaf 281058516579300508006078633551016271561822797]]],.fork 3 8 [.fork 1 3 [.fork 5 9 [.fork 1 5 [.leaf 1031276452786628815333142120221025746599974]]]]],.fork 3 4 [.fork 4 11 [.fork 2 4 [.fork 1 11 [.leaf 281059106395323290149621464033572367753951948]]],.fork 3 8 [.fork 1 3 [.fork 6 9 [.fork 1 6 [.leaf 1031276452786628815333054285228613566860962]]]]]]]]]
private def T19 : Cert := T19_0
def k19 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 2188, 4880, 6240]
theorem c19 {Q : Family} (g : EFLLeeg15.Lineair Q) (sk : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k19) : Colorable Q :=
  fixed_color (fastSound 22 k19 (candidates k19) T19 (by decide +kernel)) g sk
def models : List (List Nat) := [k16,k17,k18,k19]
theorem all_models : ∀ k ∈ models, ∀ Q : Family, EFLLeeg15.Lineair Q → Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk k → Colorable Q := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨fun _ => c16,fun _ => c17,fun _ => c18,fun _ => c19,True.intro⟩
end EFLM29Three.B24N016

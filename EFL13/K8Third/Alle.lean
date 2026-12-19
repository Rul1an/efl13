module
public import EFL13.SubmissionK8Thirty
public import EFL13.K8Third.T1_2
public import EFL13.K8Third.T1_132
public import EFL13.K8Third.T1_8192
public import EFL13.K8Third.T1_8200
public import EFL13.K8Third.T1_8720
public import EFL13.K8Third.T1_294912
public import EFL13.K8Third.T1_294944
public import EFL13.K8Third.T1_5373952
public import EFL13.K8Third.T132_258
public import EFL13.K8Third.T132_264
public import EFL13.K8Third.T132_528
public import EFL13.K8Third.T132_8720
public import EFL13.K8Third.T132_17408
public import EFL13.K8Third.T132_17440
public import EFL13.K8Third.T132_4194305
public import EFL13.K8Third.T132_4194336
public import EFL13.K8Third.T132_4194562
public import EFL13.K8Third.T132_4194592
public import EFL13.K8Third.T132_4196416
public import EFL13.K8Third.T132_4263936
public import EFL13.K8Third.T132_50331648
public import EFL13.K8Third.T132_50331649
public import EFL13.K8Third.T8720_16672
public import EFL13.K8Third.T8720_17412
public import EFL13.K8Third.T8720_17440
public import EFL13.K8Third.T8720_18496
public import EFL13.K8Third.T8720_331776
public import EFL13.K8Third.T8720_1179649
public import EFL13.K8Third.T8720_134217860
public import EFL13.K8Third.T8720_134218760
@[expose] public section
namespace EFLK8Third
open EFLK8Rows EFLK8Transport Erdos19
def kids : Nat → Nat → List Nat
  | 1, 2 => T1_2.children
  | 1, 132 => T1_132.children
  | 1, 8192 => T1_8192.children
  | 1, 8200 => T1_8200.children
  | 1, 8720 => T1_8720.children
  | 1, 294912 => T1_294912.children
  | 1, 294944 => T1_294944.children
  | 1, 5373952 => T1_5373952.children
  | 132, 258 => T132_258.children
  | 132, 264 => T132_264.children
  | 132, 528 => T132_528.children
  | 132, 8720 => T132_8720.children
  | 132, 17408 => T132_17408.children
  | 132, 17440 => T132_17440.children
  | 132, 4194305 => T132_4194305.children
  | 132, 4194336 => T132_4194336.children
  | 132, 4194562 => T132_4194562.children
  | 132, 4194592 => T132_4194592.children
  | 132, 4196416 => T132_4196416.children
  | 132, 4263936 => T132_4263936.children
  | 132, 50331648 => T132_50331648.children
  | 132, 50331649 => T132_50331649.children
  | 8720, 16672 => T8720_16672.children
  | 8720, 17412 => T8720_17412.children
  | 8720, 17440 => T8720_17440.children
  | 8720, 18496 => T8720_18496.children
  | 8720, 331776 => T8720_331776.children
  | 8720, 1179649 => T8720_1179649.children
  | 8720, 134217860 => T8720_134217860.children
  | 8720, 134218760 => T8720_134218760.children
  | _, _ => []
def starts : List (Nat × Nat) := [(1, 2),(1, 132),(1, 8192),(1, 8200),(1, 8720),(1, 294912),(1, 294944),(1, 5373952),(132, 258),(132, 264),(132, 528),(132, 8720),(132, 17408),(132, 17440),(132, 4194305),(132, 4194336),(132, 4194562),(132, 4194592),(132, 4196416),(132, 4263936),(132, 50331648),(132, 50331649),(8720, 16672),(8720, 17412),(8720, 17440),(8720, 18496),(8720, 331776),(8720, 1179649),(8720, 134217860),(8720, 134218760)]
theorem firsts : FirstOrbit.initialCodes.all (fun r => (shortSeconds r).all (fun s => starts.contains (r,s))) = true := by decide +kernel
theorem number : (starts.map (fun p => (kids p.1 p.2).length)).sum = 2299 := by decide +kernel

theorem normalize (ok : Admissible ms) (root : ms[0]?.getD 0 ∈ FirstOrbit.initialCodes)
    (second : ms[1]?.getD 0 ∈ shortSeconds (ms[0]?.getD 0))
    (total : 8 ≤ ∑ i : Fin 4, (bits ms i).card) :
    Step (ms[0]?.getD 0) (ms[1]?.getD 0) (ms[2]?.getD 0) (kids (ms[0]?.getD 0) (ms[1]?.getD 0)) := by
  have hit := List.all_eq_true.mp (List.all_eq_true.mp firsts _ root) _ second
  simp only [List.contains_iff_mem,starts,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  rcases hit with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]; exact T1_2.routes ok a b total
  · rw [a,b]; exact T1_132.routes ok a b total
  · rw [a,b]; exact T1_8192.routes ok a b total
  · rw [a,b]; exact T1_8200.routes ok a b total
  · rw [a,b]; exact T1_8720.routes ok a b total
  · rw [a,b]; exact T1_294912.routes ok a b total
  · rw [a,b]; exact T1_294944.routes ok a b total
  · rw [a,b]; exact T1_5373952.routes ok a b total
  · rw [a,b]; exact T132_258.routes ok a b total
  · rw [a,b]; exact T132_264.routes ok a b total
  · rw [a,b]; exact T132_528.routes ok a b total
  · rw [a,b]; exact T132_8720.routes ok a b total
  · rw [a,b]; exact T132_17408.routes ok a b total
  · rw [a,b]; exact T132_17440.routes ok a b total
  · rw [a,b]; exact T132_4194305.routes ok a b total
  · rw [a,b]; exact T132_4194336.routes ok a b total
  · rw [a,b]; exact T132_4194562.routes ok a b total
  · rw [a,b]; exact T132_4194592.routes ok a b total
  · rw [a,b]; exact T132_4196416.routes ok a b total
  · rw [a,b]; exact T132_4263936.routes ok a b total
  · rw [a,b]; exact T132_50331648.routes ok a b total
  · rw [a,b]; exact T132_50331649.routes ok a b total
  · rw [a,b]; exact T8720_16672.routes ok a b total
  · rw [a,b]; exact T8720_17412.routes ok a b total
  · rw [a,b]; exact T8720_17440.routes ok a b total
  · rw [a,b]; exact T8720_18496.routes ok a b total
  · rw [a,b]; exact T8720_331776.routes ok a b total
  · rw [a,b]; exact T8720_1179649.routes ok a b total
  · rw [a,b]; exact T8720_134217860.routes ok a b total
  · rw [a,b]; exact T8720_134218760.routes ok a b total
end EFLK8Third

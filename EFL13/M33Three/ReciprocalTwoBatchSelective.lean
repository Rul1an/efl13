module
public import EFL13.M33Three.ReciprocalTwoBatchCommonCut
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
open EFL13Geometry EFL13Completion
namespace Selective
abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ
def prior : List Row := [(37, 18, 18, 1, 0),(38, 18, 20, 0, 0),(39, 21, 17, 1, 0),(40, 21, 19, 0, 0),(41, 24, 16, 1, 0),(42, 24, 18, 0, 0),(43, 27, 15, 1, 0),(44, 27, 17, 0, 0),(45, 30, 14, 1, 0),(46, 30, 16, 0, 0),(47, 33, 13, 1, 0),(48, 33, 15, 0, 0),(49, 36, 12, 1, 0),(50, 36, 14, 0, 0),(51, 39, 11, 1, 0),(53, 42, 10, 1, 0),(55, 45, 9, 1, 0),(57, 48, 8, 1, 0)]
def selected : List Row := [(40, 21, 19, 0, 0),(42, 24, 18, 0, 0)]
def pending := prior.filter fun row => decide (row ∉ selected)
theorem exactRows : pending = [(37, 18, 18, 1, 0),(38, 18, 20, 0, 0),(39, 21, 17, 1, 0),(41, 24, 16, 1, 0),(43, 27, 15, 1, 0),(44, 27, 17, 0, 0),(45, 30, 14, 1, 0),(46, 30, 16, 0, 0),(47, 33, 13, 1, 0),(48, 33, 15, 0, 0),(49, 36, 12, 1, 0),(50, 36, 14, 0, 0),(51, 39, 11, 1, 0),(53, 42, 10, 1, 0),(55, 45, 9, 1, 0),(57, 48, 8, 1, 0)] ∧ pending.length = 16 ∧ pending.Nodup ∧
    selected.Nodup ∧ (selected.all fun r => decide (r ∈ prior)) = true ∧
    (pending.all fun r => decide (r ∉ selected)) = true := by
  decide +kernel

def covers (P : Family → Prop) (xs : List Row) :=
  ∀ Q : Family, Linear Q → (∀ M ∈ Q, 2 ≤ M.card) → (∀ M ∈ Q, M.card ≤ 5) →
    (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ xs → P Q → Colorable Q

theorem step {P : Family → Prop} {xs ys : List Row} (someRows : covers P ys)
    (rest : covers P (xs.filter fun row => decide (row ∉ ys))) : covers P xs := by
  intro Q lin sz cap mem hyp
  by_cases here : (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ ys
  · exact someRows Q lin sz cap here hyp
  exact rest Q lin sz cap (List.mem_filter.mpr ⟨mem,decide_eq_true here⟩) hyp

theorem pair {P : Family → Prop} (tables : FiveRemaining)
    (rest : covers P pending) : covers P prior := by
  apply step (ys := selected) _ rest
  intro Q lin sz cap mem _
  exact rowsWithFive tables lin sz cap mem
end Selective
end EFL13M33Three.QuadNine.Walk10

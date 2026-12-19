module
public import EFL13.SparseConclusion
@[expose] public section

namespace EFL13Geometry
open Finset

/-- Count the lines and their covered pairs in the same four size classes. -/
theorem rank_five_counts {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5) :
    count Q 2 + count Q 3 + count Q 4 + count Q 5 = Q.card ∧
    count Q 2 + 3*count Q 3 + 6*count Q 4 + 10*count Q 5 = 78 := by
  have split (w : ℕ → ℕ) : ∑ L ∈ Q, w L.card =
      count Q 2 * w 2 + count Q 3 * w 3 + count Q 4 * w 4 + count Q 5 * w 5 := by
    have e (L) (hl : L ∈ Q) : w L.card =
        (if L.card = 2 then w 2 else 0) + (if L.card = 3 then w 3 else 0) +
        (if L.card = 4 then w 4 else 0) + (if L.card = 5 then w 5 else 0) := by
      have lo := size L hl
      have hi := cap L hl
      interval_cases L.card <;> simp
    rw [sum_congr rfl e]
    simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, count]
  have hw := split (fun k => k.choose 2)
  rw [pair_count Q lin cover] at hw
  change 78 = count Q 2 * 1 + count Q 3 * 3 + count Q 4 * 6 + count Q 5 * 10 at hw
  have hn := split (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hn
  omega

/-- Below 21 lines there are only two residual signatures after the
geometric reductions. The bounds are on all configurations in this branch. -/
theorem last_two_low_signatures {m p t q f : ℕ} (hm : m ≤ 20)
    (f1 : 0 < f) (f3 : f ≤ 3) (sk : ¬ (f=2 ∧ 3≤q ∨ f=3 ∧ 1≤q))
    (lines : p+t+q+f = m) (pairs : p+3*t+6*q+10*f = 78)
    (shape : lowRemainder m p t q f) :
    (m=19 ∧ p=2 ∧ t=10 ∧ q=6 ∧ f=1) ∨ (m=20 ∧ p=5 ∧ t=7 ∧ q=7 ∧ f=1) := by
  obtain ⟨⟨capacity,empty1,empty2,quadlim,q8⟩,⟨quadParity,pairParity⟩,quadPair,triples⟩ := shape
  have cap := capacity (by omega)
  have lim := quadlim f1
  interval_cases f <;> interval_cases q <;> simp_all <;> omega

end EFL13Geometry

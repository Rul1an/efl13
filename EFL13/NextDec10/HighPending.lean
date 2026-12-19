module
public import EFL13.Outer.Catalog
public import EFL13.TwoDeficit
public import Mathlib.Tactic.IntervalCases
@[expose] public section

namespace EFLNextDec10
open Finset EFL13Geometry EFL13Completion

/-- Entries give total lines, pairs, triples, quads and five-point lines, in that order. -/
def highPendingProfiles : List (Nat × Nat × Nat × Nat × Nat) :=
  [(55,45,9,1,0), (56,45,11,0,0), (56,48,6,2,0), (57,48,8,1,0), (58,48,10,0,0)]

def HighPending (Q : Family) : Prop :=
  (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ highPendingProfiles

private def certifiedRows : List (Nat × Nat × Nat × Nat) :=
  [(7,0,1,0), (4,3,0,0), (2,2,1,0), (4,1,1,0),
   (1,4,0,0), (4,0,0,1), (6,0,1,0), (3,3,0,0),
   (5,2,0,0), (3,1,1,0), (7,1,0,0), (5,0,1,0),
   (2,3,0,0), (9,0,0,0), (4,2,0,0), (6,1,0,0),
   (4,0,1,0), (8,0,0,0), (3,2,0,0), (5,1,0,0)]

private theorem certified_mem {t q f s : Nat} (h : (t,q,f,s) ∈ certifiedRows) :
    EFLOuter.CertifiedProfile t q f s := by
  simp only [certifiedRows,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩
  · exact .O55_47_7_0_1_0
  · exact .O55_48_4_3_0_0
  · exact .O55_50_2_2_1_0
  · exact .O56_50_4_1_1_0
  · exact .O56_51_1_4_0_0
  · exact .O56_51_4_0_0_1
  · exact .O57_50_6_0_1_0
  · exact .O57_51_3_3_0_0
  · exact .O58_51_5_2_0_0
  · exact .O58_53_3_1_1_0
  · exact .O59_51_7_1_0_0
  · exact .O59_53_5_0_1_0
  · exact .O59_54_2_3_0_0
  · exact .O60_51_9_0_0_0
  · exact .O60_54_4_2_0_0
  · exact .O61_54_6_1_0_0
  · exact .O61_56_4_0_1_0
  · exact .O62_54_8_0_0_0
  · exact .O62_57_3_2_0_0
  · exact .O63_57_5_1_0_0

private theorem high_numeric {m p t q f s : Nat}
    (lo : 55 ≤ m) (hi : m ≤ 63) (qcap : q < 5)
    (many : 5 ≤ t + q + f + s) (lines : p + t + q + f + s = m)
    (pairs : p + 3*t + 6*q + 10*f + 15*s = 78) :
    (t,q,f,s) ∈ certifiedRows ∨ (s = 0 ∧ (m,p,t,q,f) ∈ highPendingProfiles) := by
  have ds : s ≤ 1 := by omega
  have df : f ≤ 2 := by omega
  simp only [certifiedRows,highPendingProfiles,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq]
  interval_cases s <;> interval_cases f <;> interval_cases q <;> simp_all <;> omega

private theorem high_counts {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 6) :
    (count Q 2 + count Q 3 + count Q 4 + count Q 5 + count Q 6 = Q.card) ∧
    (count Q 2 + 3*count Q 3 + 6*count Q 4 + 10*count Q 5 + 15*count Q 6 = 78) ∧
    (count Q 3 + count Q 4 + count Q 5 + count Q 6 = (EFLPairs.Exact13.longLines Q).card) := by
  have split (w : ℕ → ℕ) : ∑ L ∈ Q, w L.card =
      count Q 2 * w 2 + count Q 3 * w 3 + count Q 4 * w 4 + count Q 5 * w 5 +
        count Q 6 * w 6 := by
    have e (L) (hl : L ∈ Q) : w L.card =
        (if L.card = 2 then w 2 else 0) + (if L.card = 3 then w 3 else 0) +
        (if L.card = 4 then w 4 else 0) + (if L.card = 5 then w 5 else 0) +
        (if L.card = 6 then w 6 else 0) := by
      have lo := size L hl
      have hi := cap L hl
      interval_cases L.card <;> simp
    rw [sum_congr rfl e]
    simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, count]
  have hw := split (fun k => k.choose 2)
  rw [pair_count Q linear cover] at hw
  change 78 = count Q 2 * 1 + count Q 3 * 3 + count Q 4 * 6 + count Q 5 * 10 +
    count Q 6 * 15 at hw
  have hn := split (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hn
  have hl := split (fun k => if 3 ≤ k then 1 else 0)
  rw [← sum_filter] at hl
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id,
    Nat.reduceLeDiff, ite_true, ite_false, mul_one, mul_zero, zero_add] at hl
  change (EFLPairs.Exact13.longLines Q).card =
    count Q 3 + count Q 4 + count Q 5 + count Q 6 at hl
  exact ⟨by omega,by omega,hl.symm⟩

/-- The high branch needs only the five explicit profiles. A space in the
remaining branch also has no six-point lines. -/
theorem high_pending (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (lo : 55 ≤ Q.card) (hi : Q.card ≤ 63)
    (cap : ∀ L ∈ Q, L.card ≤ 6) (many : 5 ≤ (EFLPairs.Exact13.longLines Q).card)
    (qcap : count Q 4 < 5) :
    Colorable Q ∨ (HighPending Q ∧ count Q 6 = 0) := by
  obtain ⟨lines,pairs,long⟩ := high_counts size linear cover cap
  rcases high_numeric lo hi qcap (long.symm ▸ many) lines pairs with h | ⟨s0,pending⟩
  · exact Or.inl (EFLOuter.color_of_certified (certified_mem h) Q size linear cap rfl rfl rfl rfl)
  · exact Or.inr ⟨pending,s0⟩

end EFLNextDec10

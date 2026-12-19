module
public import EFL13.MixedPairs.Palette
public import EFL13.Submission79W
@[expose] public section

namespace EFLNextDec10
open Finset EFL13Geometry EFL13Completion
def after29 := profiles79.erase (29,8,20,0,1)
def PendingAfter29 (Q : Family) := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ after29
theorem count_after29 : after29.length = 78 ∧ after29.Nodup ∧
    (after29.filter (fun t => t.2.2.2.2 = 1)).length = 25 := by decide +kernel

theorem reduce_after29 (Q : Family) (sz : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (m : Pending79 Q) : Colorable Q ∨ PendingAfter29 Q := by
  let row := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5)
  by_cases eq : row = (29,8,20,0,1)
  · have eq' := eq
    simp only [row,Prod.mk.injEq] at eq'
    exact .inl (EFLMixedPairs.profile29_five Q ⟨sz,lin,cov⟩ cap eq'.2.1.le eq'.2.2.1.le eq'.2.2.2.1 eq'.2.2.2.2.le)
  · exact .inr ((List.mem_erase_of_ne eq).mpr m)
end EFLNextDec10

namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLNextDec10
theorem thirteen_after_m29_five
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingAfter29 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ wStarPr5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_of_seventy_nine_outside_k8_and_w_star
  intro Q sz lin cov cap mem a b small one star
  rcases reduce_after29 Q sz lin cov cap mem with yes | rest
  · exact yes
  · exact remaining Q sz lin cov cap rest a b small one star
end Erdos19

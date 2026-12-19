module
public import EFL13.M29Three.Full
public import EFL13.Submission73
@[expose] public section
namespace EFLNextDec10
open Finset EFL13Geometry EFL13Completion
def afterThree29 := afterTwo30.erase (29,9,17,3,0)
def PendingThree29 (Q : Family) := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ afterThree29
theorem count72 : afterThree29.length = 72 ∧ afterThree29.Nodup ∧
    (afterThree29.filter (fun t => t.2.2.2.2 = 1)).length = 24 := by decide +kernel
theorem reduceThree29 (Q : Family) (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ M ∈ Q, M.card ≤ 5) (m : PendingTwo30 Q) : Colorable Q ∨ PendingThree29 Q := by
  let row := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5)
  by_cases eq : row = (29,9,17,3,0)
  · have eq' := eq
    simp only [row,Prod.mk.injEq] at eq'
    have short (M) (mf : M ∈ Q) : M.card ≤ 4 := by
      have hi := cap M mf
      by_contra! h
      have five : M.card = 5 := by omega
      have pos : 0 < count Q 5 := card_pos.mpr ⟨M,mem_filter.mpr ⟨mf,five⟩⟩
      have := eq'.2.2.2.2
      omega
    exact .inl (EFLM29Three.Full.profile29 Q ⟨sz,lin,cov⟩ short eq'.2.2.2.1 eq'.2.1 (by have := eq'.2.2.1;omega))
  · exact .inr ((List.mem_erase_of_ne eq).mpr m)
end EFLNextDec10
namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLNextDec10
theorem thirteen_after_three29
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingThree29 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_two30
  intro Q sz lin cov cap mem a b small one nr
  rcases reduceThree29 Q sz lin cov cap mem with yes | rest
  · exact yes
  · exact remaining Q sz lin cov cap rest a b small one nr

theorem thirteen_after_three29_with_eighteen (low : ∀ n ∈ EFLOuter8Keys.remaining18, EFLOuter8Keys.KeyOK n)
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingThree29 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → ¬ lowFive Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_two30_with_eighteen low
  intro Q sz lin cov cap mem a b small one nr ll
  rcases reduceThree29 Q sz lin cov cap mem with yes | rest
  · exact yes
  · exact remaining Q sz lin cov cap rest a b small one nr ll
end Erdos19

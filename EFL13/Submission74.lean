module
public import EFL13.QuadHallTree.Final
public import EFL13.Submission75Eighteen
@[expose] public section
namespace EFLNextDec10
open Finset EFL13Geometry EFL13Completion
def afterQuad33 := afterFive31.erase (33,12,20,1,0)
def PendingQuad33 (Q : Family) := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ afterQuad33
theorem count74 : afterQuad33.length = 74 ∧ afterQuad33.Nodup ∧
    (afterQuad33.filter (fun t => t.2.2.2.2 = 1)).length = 24 := by decide +kernel
theorem reduceQuad33 (Q : Family) (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ M ∈ Q, M.card ≤ 5) (m : PendingFive31 Q) : Colorable Q ∨ PendingQuad33 Q := by
  let row := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5)
  by_cases eq : row = (33,12,20,1,0)
  · have eq' := eq
    simp only [row,Prod.mk.injEq] at eq'
    have short (M) (mf : M ∈ Q) : M.card ≤ 4 := by
      have hi := cap M mf
      by_contra! h
      have five : M.card = 5 := by omega
      have pos : 0 < count Q 5 := card_pos.mpr ⟨M,mem_filter.mpr ⟨mf,five⟩⟩
      have := eq'.2.2.2.2
      omega
    exact .inl (EFLQuadHall.profile EFLQuadHallTree.all Q ⟨sz,lin,cov⟩ short eq'.2.2.2.1 eq'.2.1 (by have := eq'.2.2.1;omega))
  · exact .inr ((List.mem_erase_of_ne eq).mpr m)
end EFLNextDec10
namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLNextDec10
theorem thirteen_after_quad33
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingQuad33 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_five31
  intro Q sz lin cov cap mem a b small one nr
  rcases reduceQuad33 Q sz lin cov cap mem with yes | rest
  · exact yes
  · exact remaining Q sz lin cov cap rest a b small one nr

theorem thirteen_after_quad33_with_eighteen (low : ∀ n ∈ EFLOuter8Keys.remaining18, EFLOuter8Keys.KeyOK n)
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingQuad33 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → ¬ lowFive Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_five31_with_eighteen low
  intro Q sz lin cov cap mem a b small one nr ll
  rcases reduceQuad33 Q sz lin cov cap mem with yes | rest
  · exact yes
  · exact remaining Q sz lin cov cap rest a b small one nr ll
end Erdos19

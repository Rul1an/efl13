module
public import EFL13.M31OneSets.All
public import EFL13.MixedPairs.After29
@[expose] public section

namespace EFLM31One
open Finset EFL13Geometry
theorem one_quad_nine_pairs (Q : Family) (g : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (q1 : count Q 4 = 1) (p9 : count Q 2 = 9)
    (t22 : count Q 3 ≤ 22) : EFL13Completion.Colorable Q := profile EFLM31Cases.all Q g cap q1 p9 t22
end EFLM31One

namespace EFLNextDec10
open Finset EFL13Geometry EFL13Completion
def after31 := after29.erase (31,9,21,1,0)
def PendingAfter31 (Q : Family) := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ after31
theorem count_after31 : after31.length = 77 ∧ after31.Nodup ∧
    (after31.filter (fun t => t.2.2.2.2 = 1)).length = 25 := by decide +kernel

theorem reduce_after31 (Q : Family) (sz : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (m : PendingAfter29 Q) : Colorable Q ∨ PendingAfter31 Q := by
  let row := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5)
  by_cases eq : row = (31,9,21,1,0)
  · have eq' := eq
    simp only [row,Prod.mk.injEq] at eq'
    left
    apply EFLM31One.one_quad_nine_pairs Q ⟨sz,lin,cov⟩ _ eq'.2.2.2.1 eq'.2.1 (by have := eq'.2.2.1; omega)
    intro L l
    have top := cap L l
    by_contra! h
    have p : 0 < count Q 5 := card_pos.mpr ⟨L,mem_filter.mpr ⟨l,by omega⟩⟩
    omega
  · exact .inr ((List.mem_erase_of_ne eq).mpr m)
end EFLNextDec10

namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLNextDec10
theorem thirteen_after_m31_one_quad
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingAfter31 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ wStarPr5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_m29_five
  intro Q sz lin cov cap mem a b small one star
  rcases reduce_after31 Q sz lin cov cap mem with yes | rest
  · exact yes
  · exact remaining Q sz lin cov cap rest a b small one star
end Erdos19

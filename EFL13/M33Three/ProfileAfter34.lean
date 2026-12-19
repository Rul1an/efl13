module
public import EFL13.M32Double.Result
public import EFL13.M33Three.QuadLine34Closed
@[expose] public section

namespace EFLNextDec10
open Finset EFL13Geometry EFL13Completion

def afterTwo34 := afterTwo32.erase (34,15,17,2,0)
def PendingTwo34 (Q : Family) :=
  (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ afterTwo34

theorem count68 : afterTwo34.length = 68 ∧ afterTwo34.Nodup ∧
    (afterTwo34.filter (fun t => t.2.2.2.2 = 1)).length = 23 := by decide +kernel

theorem reduceTwo34 (Q : Family) (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (cov : Covers Q) (cap : ∀ M ∈ Q, M.card ≤ 5) (m : PendingTwo32 Q) :
    Colorable Q ∨ PendingTwo34 Q := by
  let row := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5)
  by_cases eq : row = (34,15,17,2,0)
  · simp only [row,Prod.mk.injEq] at eq
    left
    apply EFLTwoQuadTypes.Actual.colour_at_34 sz _ lin cov eq.1 eq.2.2.2.1
    intro L l
    have top := cap L l
    by_contra! hi
    have pos : 0 < count Q 5 := card_pos.mpr ⟨L,mem_filter.mpr ⟨l,by omega⟩⟩
    omega
  · exact .inr ((List.mem_erase_of_ne eq).mpr m)
end EFLNextDec10

namespace Erdos19
open EFLNextDec10 EFL13Geometry EFL13Completion

theorem thirteen_after_two34
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingTwo34 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_two32
  intro Q sz lin cov cap mem a b small one nr
  rcases reduceTwo34 Q sz lin cov cap mem with yes | rest
  · exact yes
  · exact remaining Q sz lin cov cap rest a b small one nr
end Erdos19

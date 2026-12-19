module
public import EFL13.M33Three.LeafSharpResolve
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}
def Limit (Q : Family) :=
  count Q 3 = 11 → (∀ x, degree Q x ≤ 4) → apart Q →
    ∀ z, degree Q z = 1 → (∀ x, x ≠ z → 2 ≤ degree Q x) → Six (tri Q)

theorem limit (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card)
    (cap : ∀ U ∈ Q, U.card ≤ 3) (no : ¬ Colorable Q) : Limit Q := by
  intro t top sep z one low
  have pos : 0 < (centres Q).card := by
    by_contra n
    apply no
    apply Five.degreeThree lin sz cap t.ge
    intro x
    have ne : degree Q x ≠ 4 := fun h =>
      n (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    have := top x
    omega
  exact (leafOrSix lin t sz cap top sep pos one low).resolve_left no

theorem finishShort (lin : Linear Q) (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (rest : Outstanding Q → Limit Q → Colorable Q) : Colorable Q := by
  by_contra no
  exact no (rest (cut lin lo hi sz cap no) (limit lin sz cap no))

/-- The extra filter is transportable without importing the full graph certificate. -/
theorem refineAt (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card)
    (next : ((∀ U ∈ Q, U.card ≤ 3) → Limit Q) → Colorable Q) : Colorable Q := by
  by_contra no
  exact no (next fun cap => limit lin sz cap no)
end Sharp
end EFL13M33Three.Outside.Regular.Leaf

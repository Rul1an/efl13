module
public import EFL13.M33Three.FiveVacancyPatch

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset
variable {X U : Finset Point} {G : Board}

theorem boardBound (inside : ∀ z ∈ G, z.1 ∈ X) :
    G.card ≤ ∑ x ∈ X, (fibre G x).card := by
  let H (x : Point) := (fibre G x).image (Prod.mk x)
  have sub : G ⊆ X.biUnion H := by
    rintro ⟨x,b⟩ h
    exact mem_biUnion.mpr ⟨x,inside _ h,mem_image.mpr
      ⟨b,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum (fun _ _ => card_image_le)))

/-- Three picks, in descending order of required list size. A reserved
point may donate a cell only if its list still contains three shades. -/
theorem extraPick (eight : X.card = 8) (three : U.card = 3)
    (inside : ∀ z ∈ G, z.1 ∈ X) (small : ∀ x ∈ X, (fibre G x).card ≤ 4)
    (many : 17 ≤ G.card) (A : Finset Point) (few : A.card ≤ 2) :
    ∃ x ∈ X, x ∉ A ∧ 3 ≤ (fibre G x).card + A.card ∧
      (x ∈ U → 3 ≤ (fibre G x).card) := by
  by_contra! no
  let k := A.card
  have B : (∑ x ∈ X, (fibre G x).card) ≤
      ∑ x ∈ X, ((2-k) + (if x ∈ U then k else 0) +
                           (if x ∈ A then 2+k else 0)) := by
    apply sum_le_sum
    intro x h
    have := small x h
    unfold k
    by_cases a : x ∈ A
    · simp only [a,ite_true]; omega
    have bad := no x h a
    by_cases u : x ∈ U
    · simp only [u,a,ite_false,ite_true]
      by_contra! fail
      have := bad (by omega)
      omega
    simp only [u,a,ite_false]
    by_contra! fail
    exact u (bad (by omega)).1
  have lim := (many.trans (boardBound inside)).trans B
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul,eight] at lim
  have le : (X.filter (· ∈ U)).card ≤ 3 :=
    (card_le_card (fun _ h => (mem_filter.mp h).2 : X.filter (· ∈ U) ⊆ U)).trans three.le
  have lt : (X.filter (· ∈ A)).card ≤ A.card :=
    card_le_card (fun _ h => (mem_filter.mp h).2 : X.filter (· ∈ A) ⊆ A)
  unfold k at lim
  rcases (by omega : A.card = 0 ∨ A.card = 1 ∨ A.card = 2) with e|e|e <;>
    rw [e] at lim <;> omega

end EFL13M33Three.Vacancy

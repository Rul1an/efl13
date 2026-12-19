module
public import EFL13.M33Three.FiveExtraPack

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset
variable {X U : Finset Point} {G : Board}

theorem donorPick (eight : X.card = 8) (three : U.card = 3)
    (inside : ∀ z ∈ G, z.1 ∈ X) (small : ∀ x ∈ X, (fibre G x).card ≤ 4)
    (p : Point) (many : (18 ≤ G.card ∧ 3 ≤ (fibre G p).card) ∨
      (15 ≤ G.card ∧ ∃ x ∈ X, 3 ≤ (fibre G x).card)) (guarded : Bool)
    (protect : guarded = true → 18 ≤ G.card) (A : Finset Point) (few : A.card ≤ 2) :
    ∃ x ∈ X, x ∉ A ∧ (guarded = true → x=p → 4 ≤ (fibre G p).card) ∧ 3 ≤ (fibre G x).card + A.card ∧
      (x ∈ U → 3 ≤ (fibre G x).card) := by
  by_contra! no
  by_cases first : guarded = false ∧ A.card = 0
  · obtain ⟨x,hx,dx⟩ : ∃ x ∈ X, 3 ≤ (fibre G x).card := by
      rcases many with h|h
      · obtain ⟨x,hx,_,a,_⟩ := extraPick eight three inside small (by omega) ∅ (by simp)
        exact ⟨x,hx,by simpa using a⟩
      exact h.2
    have := no x hx (by simp [card_eq_zero.mp first.2]) (by simp [first.1]) (by omega)
    omega
  let k := A.card
  have B : (∑ x ∈ X, (fibre G x).card) ≤
      ∑ x ∈ X, ((2-k) + (if x ∈ U then k else 0) +
                           (if x ∈ A then 2+k else 0) +
                           (if x=p then (if guarded then 1+k else 0) else 0)) := by
    apply sum_le_sum
    intro x h
    have := small x h
    unfold k
    by_cases a : x ∈ A
    · simp only [a,ite_true]; omega
    by_cases q : guarded = true → x=p → 4 ≤ (fibre G p).card
    case neg =>
      push Not at q
      obtain ⟨g,e,l⟩ := q
      subst x
      simp only [a,g,ite_true,ite_false]
      omega
    have bad := no x h a q
    by_cases u : x ∈ U
    · simp only [u,a,ite_false,ite_true]
      by_contra! fail
      have := bad (by omega)
      omega
    simp only [u,a,ite_false]
    by_contra! fail
    exact u (bad (by omega)).1
  have lim := (boardBound inside).trans B
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,
    sum_const,smul_eq_mul,
    sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul,eight] at lim
  have le : (X.filter (· ∈ U)).card ≤ 3 :=
    (card_le_card (fun _ h => (mem_filter.mp h).2 : X.filter (· ∈ U) ⊆ U)).trans three.le
  have lt : (X.filter (· ∈ A)).card ≤ A.card :=
    card_le_card (fun _ h => (mem_filter.mp h).2 : X.filter (· ∈ A) ⊆ A)
  have lp : (X.filter (· = p)).card ≤ 1 :=
    card_le_one.mpr (fun _ h _ j => (mem_filter.mp h).2.trans (mem_filter.mp j).2.symm)
  unfold k at lim
  rcases (by omega : A.card = 0 ∨ A.card = 1 ∨ A.card = 2) with e|e|e <;>
    cases guarded <;> simp only [e,ite_true,Bool.false_eq_true,ite_false] at lim <;> simp_all <;> omega

end EFL13M33Three.Vacancy

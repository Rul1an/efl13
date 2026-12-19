module
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Tactic
@[expose] public section

namespace EFLK8PairHall
open Finset

/-- Pair the four edges on one side with the four on the other. Each nonempty
owner occurs at most twice on each side. Equal nonempty owners are forbidden. -/
theorem partners {α : Type*} [DecidableEq α] (left right : Fin 4 → Option α)
    (lc : ∀ a, (univ.filter (fun x => left x = some a)).card ≤ 2)
    (rc : ∀ a, (univ.filter (fun y => right y = some a)).card ≤ 2) :
    ∃ p : Equiv.Perm (Fin 4), ∀ x a, left x = some a → right (p x) ≠ some a := by
  classical
  let choices (x : Fin 4) := match left x with
    | none => (univ : Finset (Fin 4))
    | some a => univ \ univ.filter (fun y => right y = some a)
  have size (x) : 2 ≤ (choices x).card := by
    cases t : left x with
    | none => simp [choices,t]
    | some a =>
      have h := rc a
      simp only [choices,t,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega
  have allowed (x y : Fin 4) : y ∉ choices x ↔ ∃ a, left x = some a ∧ right y = some a := by
    cases t : left x <;> simp [choices,t]
  have hall (s : Finset (Fin 4)) : s.card ≤ (s.biUnion choices).card := by
    rcases s.eq_empty_or_nonempty with rfl | non
    · simp
    by_cases small : s.card ≤ 2
    · obtain ⟨x,hx⟩ := non
      exact small.trans ((size x).trans (card_le_card (subset_biUnion_of_mem choices hx)))
    · have full : s.biUnion choices = univ := by
        apply eq_univ_of_forall
        intro y
        by_contra miss
        obtain ⟨x,hx⟩ := non
        have blocked (u) (hu : u ∈ s) := (allowed u y).mp (fun h => miss (mem_biUnion.mpr ⟨u,hu,h⟩))
        obtain ⟨a,_,ya⟩ := blocked x hx
        have sub : s ⊆ univ.filter (fun u => left u = some a) := by
          intro u hu
          obtain ⟨b,ub,yb⟩ := blocked u hu
          exact mem_filter.mpr ⟨mem_univ _,(yb.symm.trans ya) ▸ ub⟩
        exact small ((card_le_card sub).trans (lc a))
      rw [full]; exact card_le_univ s
  obtain ⟨p,inj,hp⟩ := (all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  refine ⟨Equiv.ofBijective p ⟨inj,Finite.surjective_of_injective inj⟩,?_⟩
  intro x a l r
  exact ((allowed x (p x)).mpr ⟨a,l,r⟩) (hp x)

end EFLK8PairHall

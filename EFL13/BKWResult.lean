module
public import EFL13.BKWRanking
@[expose] public section

/-!
# Lemma 1 (Borodin–Kostochka–Woodall 1997, Thm 1.1, simple bipartite graphs)

`list_edge_colouring`: lists of size `≥ max (d u) (d w)` give a proper list edge colouring.
Route: rankings from `exists_goodRank` (1C), kernels from `stable_kernel` (1B), colouring
from `kernel_colouring` (1A).

The requested statement needs a colour to exist when `E = ∅` (a total function
`α × β → κ` must be produced); `literal_statement_needs_colour` shows it is false for
`E = ∅`, `κ = Empty`. Hence the two forms below: with `[Nonempty κ]`, or with `E.Nonempty`.
-/

open Finset

namespace BKW

variable {α β κ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq κ]

theorem list_edge_colouring [Nonempty κ] (E : Finset (α × β)) (Λ : α × β → Finset κ)
    (big : ∀ e ∈ E, max (degL E e.1) (degR E e.2) ≤ (Λ e).card) :
    ∃ c : α × β → κ, (∀ e ∈ E, c e ∈ Λ e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → c e ≠ c f := by
  obtain ⟨p, q, ⟨hpinj, hqinj⟩, hgood⟩ := exists_goodRank E
  have hout : ∀ e ∈ E, #(E.filter (arc p q e)) < #(Λ e) := by
    intro e he
    have h1 : #(E.filter (arc p q e)) ≤ outdeg E p q e := by
      unfold outdeg
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro f hf
      obtain ⟨hfE, h⟩ := mem_filter.1 hf
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_union_left _ (mem_filter.2 ⟨hfE, h1.symm, h2⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hfE, h1.symm, h2⟩)
    have h2 := hgood e he
    have h3 := big e he
    omega
  obtain ⟨c, hcL, hcp⟩ :=
    kernel_colouring (arc p q) E (fun S _ => stable_kernel p q S) E subset_rfl Λ hout
  refine ⟨c, hcL, fun e he f hf hne hadj => ?_⟩
  rcases hadj with h | h
  · rcases lt_trichotomy (p e) (p f) with hlt | heq | hgt
    · exact hcp e he f hf (Or.inl ⟨h, hlt⟩)
    · exact absurd (hpinj e he f hf h heq) hne
    · exact (hcp f hf e he (Or.inl ⟨h.symm, hgt⟩)).symm
  · rcases lt_trichotomy (q e) (q f) with hlt | heq | hgt
    · exact hcp e he f hf (Or.inr ⟨h, hlt⟩)
    · exact absurd (hqinj e he f hf h heq) hne
    · exact (hcp f hf e he (Or.inr ⟨h.symm, hgt⟩)).symm

/-- The same statement without `Nonempty κ`, for a nonempty edge set. -/
theorem list_edge_colouring_of_nonempty (E : Finset (α × β)) (Λ : α × β → Finset κ)
    (big : ∀ e ∈ E, max (degL E e.1) (degR E e.2) ≤ (Λ e).card) (hE : E.Nonempty) :
    ∃ c : α × β → κ, (∀ e ∈ E, c e ∈ Λ e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → c e ≠ c f := by
  obtain ⟨e, he⟩ := hE
  have h1 : 0 < degL E e.1 := card_pos.2 ⟨e, mem_filter.2 ⟨he, rfl⟩⟩
  obtain ⟨k, -⟩ := card_pos.1 (lt_of_lt_of_le (lt_of_lt_of_le h1 (le_max_left _ _)) (big e he))
  have : Nonempty κ := ⟨k⟩
  exact list_edge_colouring E Λ big

/-- Without a colour, the requested statement fails for `E = ∅`. -/
theorem literal_statement_needs_colour :
    ¬ ∀ (E : Finset (Unit × Unit)) (Λ : Unit × Unit → Finset Empty),
      (∀ e ∈ E, max (degL E e.1) (degR E e.2) ≤ (Λ e).card) →
      ∃ c : Unit × Unit → Empty, (∀ e ∈ E, c e ∈ Λ e) ∧
        ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → c e ≠ c f := by
  intro h
  obtain ⟨c, -⟩ := h ∅ (fun _ => ∅) (by simp)
  exact (c ((), ())).elim

/-- Galvin's theorem: lists of size at least the maximum degree. -/
theorem galvin [Nonempty κ] (E : Finset (α × β)) (Λ : α × β → Finset κ)
    (hΛ : ∀ e ∈ E, maxdeg E ≤ (Λ e).card) :
    ∃ c : α × β → κ, (∀ e ∈ E, c e ∈ Λ e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → c e ≠ c f :=
  list_edge_colouring E Λ fun e he => (max_le (degL_le_maxdeg he) (degR_le_maxdeg he)).trans (hΛ e he)

end BKW

#check @BKW.list_edge_colouring
#check @BKW.list_edge_colouring_of_nonempty
#check @BKW.galvin

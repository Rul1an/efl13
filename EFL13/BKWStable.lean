module
public import EFL13.BKWBasic
@[expose] public section

/-!
# Onderdeel 1B: Gale–Shapley, existence of a stable matching

For arbitrary keys `p q`, every finite edge set `S` has a kernel for `arc p q`.
Proof: a descent on the set `P ⊆ S` of edges that have not been rejected. Every left
vertex proposes its `p`-best edge of `P` (`props P`); every right vertex holds its `q`-best
proposal (`holds P`). If some proposal is not held, it is rejected (erased from `P`).
Invariant: every rejected edge is beaten at its right endpoint by a current proposal.
-/

open Finset

namespace BKW

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Edges of `P` that are `p`-maximal at their left endpoint. -/
def props (p : α × β → ℕ) (P : Finset (α × β)) : Finset (α × β) :=
  P.filter (fun e => ∀ f ∈ P, f.1 = e.1 → p f ≤ p e)

/-- Proposals that are `q`-maximal among the proposals at their right endpoint. -/
def holds (p q : α × β → ℕ) (P : Finset (α × β)) : Finset (α × β) :=
  (props p P).filter (fun e => ∀ f ∈ props p P, f.2 = e.2 → q f ≤ q e)

/-- A value beaten by some proposal at `b` is beaten by a held proposal at `b`. -/
lemma exists_hold (p q : α × β → ℕ) (P : Finset (α × β)) {g : α × β} (hg : g ∈ props p P)
    {t : ℕ} (ht : t < q g) : ∃ h ∈ holds p q P, h.2 = g.2 ∧ t < q h := by
  obtain ⟨h, hh, hmax⟩ := ((props p P).filter (fun f => f.2 = g.2)).exists_max_image q
    ⟨g, mem_filter.2 ⟨hg, rfl⟩⟩
  obtain ⟨hhP, hh2⟩ := mem_filter.1 hh
  refine ⟨h, mem_filter.2 ⟨hhP, fun f hf hf2 => hmax f (mem_filter.2 ⟨hf, hf2.trans hh2⟩)⟩,
    hh2, lt_of_lt_of_le ht (hmax g (mem_filter.2 ⟨hg, rfl⟩))⟩

lemma holds_subset_props_erase (p q : α × β → ℕ) (P : Finset (α × β)) {e : α × β}
    (he : e ∉ holds p q P) : holds p q P ⊆ props p (P.erase e) := by
  intro h hh
  have hprop := (mem_filter.1 hh).1
  obtain ⟨hP, hmax⟩ := mem_filter.1 hprop
  have hne : h ≠ e := by rintro rfl; exact he hh
  exact mem_filter.2 ⟨mem_erase.2 ⟨hne, hP⟩, fun f hf => hmax f (mem_of_mem_erase hf)⟩

theorem stable_kernel (p q : α × β → ℕ) (S : Finset (α × β)) :
    ∃ K, IsKernel (arc p q) S K := by
  classical
  suffices H : ∀ P ⊆ S, (∀ f ∈ S, f ∉ P → ∃ g ∈ props p P, g.2 = f.2 ∧ q f < q g) →
      ∃ K, IsKernel (arc p q) S K from H S subset_rfl (fun f hf hfS => absurd hf hfS)
  intro P
  induction P using Finset.strongInduction with
  | H P ih =>
  intro hPS hinv
  by_cases hstop : ∀ e ∈ props p P, e ∈ holds p q P
  · refine ⟨props p P, (filter_subset _ _).trans hPS, ?_, ?_⟩
    · rintro x hx y hy (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have := (mem_filter.1 hx).2 y (mem_filter.1 hy).1 h1.symm
        omega
      · have := (mem_filter.1 (hstop x hx)).2 y hy h1.symm
        omega
    · intro x hxS hxK
      by_cases hxP : x ∈ P
      · obtain ⟨g, hg, hmax⟩ := (P.filter (fun f => f.1 = x.1)).exists_max_image p
          ⟨x, mem_filter.2 ⟨hxP, rfl⟩⟩
        obtain ⟨hgP, hg1⟩ := mem_filter.1 hg
        have hgK : g ∈ props p P :=
          mem_filter.2 ⟨hgP, fun f hf hf1 => hmax f (mem_filter.2 ⟨hf, hf1.trans hg1⟩)⟩
        refine ⟨g, hgK, Or.inl ⟨hg1.symm, ?_⟩⟩
        by_contra hle
        exact hxK (mem_filter.2 ⟨hxP, fun f hf hf1 =>
          le_trans (hmax f (mem_filter.2 ⟨hf, hf1⟩)) (not_lt.1 hle)⟩)
      · obtain ⟨g, hg, hg2, hlt⟩ := hinv x hxS hxP
        exact ⟨g, hg, Or.inr ⟨hg2.symm, hlt⟩⟩
  · push Not at hstop
    obtain ⟨e, heprop, hehold⟩ := hstop
    have heP : e ∈ P := (mem_filter.1 heprop).1
    have hsub := holds_subset_props_erase p q P hehold
    refine ih (P.erase e) (erase_ssubset heP) ((erase_subset _ _).trans hPS) ?_
    intro f hfS hfP
    by_cases hfe : f = e
    · subst hfe
      have : ¬ ∀ g ∈ props p P, g.2 = f.2 → q g ≤ q f := fun h => hehold (mem_filter.2 ⟨heprop, h⟩)
      push Not at this
      obtain ⟨g, hg, hg2, hlt⟩ := this
      obtain ⟨h, hh, hh2, hlt'⟩ := exists_hold p q P hg hlt
      exact ⟨h, hsub hh, hh2.trans hg2, hlt'⟩
    · have hfP' : f ∉ P := fun h => hfP (mem_erase.2 ⟨hfe, h⟩)
      obtain ⟨g, hg, hg2, hlt⟩ := hinv f hfS hfP'
      obtain ⟨h, hh, hh2, hlt'⟩ := exists_hold p q P hg hlt
      exact ⟨h, hsub hh, hh2.trans hg2, hlt'⟩

end BKW


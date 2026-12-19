module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max
@[expose] public section

/-! Generic greedy colouring of a family of lines from a degeneracy order. -/
namespace EFLF3
open Finset

variable {α : Type*} [DecidableEq α]

/-- The lines of `S` other than `L` that meet `L`. -/
def nbrs (S : Finset (Finset α)) (L : Finset α) : Finset (Finset α) :=
  S.filter (fun M => M ≠ L ∧ (L ∩ M).Nonempty)

/-- Every nonempty subfamily has a line meeting at most `n` other lines of the subfamily. -/
def Degenerate (n : ℕ) (Q : Finset (Finset α)) : Prop :=
  ∀ S ⊆ Q, S.Nonempty → ∃ L ∈ S, (nbrs S L).card ≤ n

/-- If lines can be removed one by one so that each removed line meets at most `n`
of the lines still present, then `n + 1` colours suffice. -/
theorem colour_of_degenerate {n : ℕ} {Q : Finset (Finset α)} (h : Degenerate n Q) :
    ∃ c : Finset α → Fin (n + 1),
      ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).Nonempty → c L ≠ c M := by
  induction Q using Finset.strongInduction with
  | H Q ih =>
    by_cases non : Q.Nonempty
    swap
    · exact ⟨fun _ => 0, by simp [not_nonempty_iff_eq_empty.mp non]⟩
    obtain ⟨L, hl, small⟩ := h Q subset_rfl non
    obtain ⟨c, hc⟩ := ih _ (erase_ssubset hl)
      (fun S sub ne => h S (sub.trans (erase_subset _ _)) ne)
    have free : ∃ d : Fin (n + 1), d ∉ (nbrs Q L).image c := by
      by_contra! full
      have k := card_le_card (show univ ⊆ (nbrs Q L).image c from fun i _ => full i)
      have t := card_image_le (f := c) (s := nbrs Q L)
      rw [card_univ, Fintype.card_fin] at k
      omega
    obtain ⟨d, hd⟩ := free
    have apart (M : Finset α) (hm : M ∈ Q) (ne : M ≠ L) (meet : (L ∩ M).Nonempty) :
        c M ≠ d := fun eq => hd (mem_image.mpr ⟨M, mem_filter.mpr ⟨hm, ne, meet⟩, eq⟩)
    refine ⟨fun M => if M = L then d else c M, ?_⟩
    intro B hb C hC ne meet
    by_cases u : B = L <;> by_cases v : C = L <;> simp only [u, v, ite_true, ite_false]
    · exact (ne (u.trans v.symm)).elim
    · subst u
      exact (apart C hC v meet).symm
    · subst v
      exact apart B hb u (by rwa [inter_comm])
    · exact hc _ (mem_erase.mpr ⟨u, hb⟩) _ (mem_erase.mpr ⟨v, hC⟩) ne meet

/-- A ranking in which every line meets at most `n` lines of equal or higher rank
gives a degeneracy order: remove lines in increasing rank. -/
theorem degenerate_of_rank {n : ℕ} {Q : Finset (Finset α)} (φ : Finset α → ℕ)
    (h : ∀ L ∈ Q, (Q.filter (fun M => M ≠ L ∧ (L ∩ M).Nonempty ∧ φ L ≤ φ M)).card ≤ n) :
    Degenerate n Q := by
  intro S sub non
  obtain ⟨L, hl, least⟩ := exists_min_image S φ non
  refine ⟨L, hl, (card_le_card ?_).trans (h L (sub hl))⟩
  intro M hm
  obtain ⟨ms, ne, meet⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨sub ms, ne, meet, least M ms⟩

/-- The subtype form of a colouring, as used in the fixed-thirteen project. -/
theorem subtype_colour {k : ℕ} {Q : Finset (Finset α)}
    (h : ∃ c : Finset α → Fin k, ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).Nonempty → c L ≠ c M) :
    ∃ c : ↥Q → Fin k, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun L => c L.val, ?_⟩
  rintro L M ne ⟨x, hx, hy⟩
  exact hc _ L.property _ M.property (fun e => ne (Subtype.ext e)) ⟨x, mem_inter.mpr ⟨hx, hy⟩⟩

variable {β : Type*} [DecidableEq β]

/-- Colourings pull back along a bijection of the points. -/
theorem colour_transport {k : ℕ} (e : α ≃ β) (Q : Finset (Finset α))
    (h : ∃ c : Finset β → Fin k, ∀ L ∈ Q.image (·.image e), ∀ M ∈ Q.image (·.image e),
      L ≠ M → (L ∩ M).Nonempty → c L ≠ c M) :
    ∃ c : Finset α → Fin k, ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).Nonempty → c L ≠ c M := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun L => c (L.image e), ?_⟩
  intro L hl M hm ne meet
  apply hc _ (mem_image_of_mem _ hl) _ (mem_image_of_mem _ hm)
  · exact fun eq => ne (image_injective e.injective eq)
  · obtain ⟨x, hx⟩ := meet
    obtain ⟨xl, xm⟩ := mem_inter.mp hx
    exact ⟨e x, mem_inter.mpr ⟨mem_image_of_mem _ xl, mem_image_of_mem _ xm⟩⟩

end EFLF3


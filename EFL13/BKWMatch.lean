module
public import EFL13.BKWStable
public import Mathlib.Combinatorics.Hall.Finite
@[expose] public section

/-!
# Onderdeel 1C, deel 1: matchings that saturate the left vertices of maximum degree

* `maxdeg E`: the maximum degree.
* `Peel E Δ M TU TW`: the output of one peeling step of the ranking construction.
* `Valid E U M`: `M ⊆ E` is a matching, every edge of `M` starts in `U`, and `M` saturates `U`.
* `exists_valid`: Hall's theorem gives a valid matching when every vertex of `U` has degree `Δ`
  and every right degree is at most `Δ`.
* `valid_swap`, `score_swap`: replacing the edge `e` of `M` by the edge `(e.1, w)` to an
  uncovered vertex `w`.
-/

open Finset

namespace BKW

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def maxdeg (E : Finset (α × β)) : ℕ := E.sup (fun e => max (degL E e.1) (degR E e.2))

lemma degL_le_maxdeg {E : Finset (α × β)} {e : α × β} (he : e ∈ E) : degL E e.1 ≤ maxdeg E :=
  (le_max_left _ _).trans (le_sup (f := fun e => max (degL E e.1) (degR E e.2)) he)

lemma degR_le_maxdeg {E : Finset (α × β)} {e : α × β} (he : e ∈ E) : degR E e.2 ≤ maxdeg E :=
  (le_max_right _ _).trans (le_sup (f := fun e => max (degL E e.1) (degR E e.2)) he)

/-- One peeling step: a nonempty matching `M ⊆ E` whose edges are put on top at `TU`/`TW`
and at the bottom elsewhere. -/
structure Peel (E : Finset (α × β)) (Δ : ℕ) (M : Finset (α × β)) (TU : Finset α)
    (TW : Finset β) : Prop where
  sub : M ⊆ E
  ne : M.Nonempty
  matchL : ∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 → e = f
  matchR : ∀ e ∈ M, ∀ f ∈ M, e.2 = f.2 → e = f
  top : ∀ e ∈ M, e.1 ∈ TU ∨ e.2 ∈ TW
  coverU : ∀ a ∈ TU, ∃ e ∈ M, e.1 = a
  coverW : ∀ b ∈ TW, ∃ e ∈ M, e.2 = b
  indep : ∀ f ∈ E, f.1 ∈ TU → f.2 ∉ TW
  degU : ∀ a ∈ TU, degL E a = Δ
  degW : ∀ b ∈ TW, degR E b = Δ
  hotU : ∀ f ∈ E, f.1 ∈ TU → degR E f.2 = Δ → ∃ e ∈ M, e.2 = f.2
  hotW : ∀ f ∈ E, f.2 ∈ TW → degL E f.1 = Δ → ∃ e ∈ M, e.1 = f.1

def Valid (E : Finset (α × β)) (U : Finset α) (M : Finset (α × β)) : Prop :=
  M ⊆ E ∧ (∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 → e = f) ∧ (∀ e ∈ M, ∀ f ∈ M, e.2 = f.2 → e = f) ∧
    (∀ e ∈ M, e.1 ∈ U) ∧ ∀ a ∈ U, ∃ e ∈ M, e.1 = a

def score (W : Finset β) (M : Finset (α × β)) : ℕ := #(M.filter (fun e => e.2 ∈ W))

lemma valid_swap {E : Finset (α × β)} {U : Finset α} {M : Finset (α × β)} (hM : Valid E U M)
    {e : α × β} (he : e ∈ M) {w : β} (hw : (e.1, w) ∈ E) (hfree : ∀ g ∈ M, g.2 ≠ w) :
    Valid E U (insert (e.1, w) (M.erase e)) := by
  obtain ⟨hsub, hL, hR, hU, hsat⟩ := hM
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    rcases mem_insert.1 hg with rfl | hg
    · exact hw
    · exact hsub (mem_of_mem_erase hg)
  · intro g hg h hh hgh
    rcases mem_insert.1 hg with rfl | hg <;> rcases mem_insert.1 hh with rfl | hh
    · rfl
    · exact absurd (hL _ (mem_of_mem_erase hh) e he hgh.symm) (ne_of_mem_erase hh)
    · exact absurd (hL _ (mem_of_mem_erase hg) e he hgh) (ne_of_mem_erase hg)
    · exact hL _ (mem_of_mem_erase hg) _ (mem_of_mem_erase hh) hgh
  · intro g hg h hh hgh
    rcases mem_insert.1 hg with rfl | hg <;> rcases mem_insert.1 hh with rfl | hh
    · rfl
    · exact absurd hgh.symm (hfree _ (mem_of_mem_erase hh))
    · exact absurd hgh (hfree _ (mem_of_mem_erase hg))
    · exact hR _ (mem_of_mem_erase hg) _ (mem_of_mem_erase hh) hgh
  · intro g hg
    rcases mem_insert.1 hg with rfl | hg
    · exact hU e he
    · exact hU g (mem_of_mem_erase hg)
  · intro a ha
    obtain ⟨g, hg, rfl⟩ := hsat a ha
    by_cases hge : g = e
    · subst hge
      exact ⟨(g.1, w), mem_insert_self _ _, rfl⟩
    · exact ⟨g, mem_insert_of_mem (mem_erase.2 ⟨hge, hg⟩), rfl⟩

lemma score_swap (W : Finset β) {M : Finset (α × β)} {e : α × β} (he : e ∈ M) {w : β}
    (hfree : ∀ g ∈ M, g.2 ≠ w) (hw : w ∈ W) :
    score W (insert (e.1, w) (M.erase e)) = score W M + (if e.2 ∈ W then 0 else 1) := by
  have hnot : (e.1, w) ∉ (M.filter (fun g => g.2 ∈ W)).erase e :=
    fun h => hfree _ (mem_filter.1 (mem_of_mem_erase h)).1 rfl
  unfold score
  rw [filter_insert, filter_erase]
  simp only [hw, ite_true]
  rw [card_insert_of_notMem hnot]
  by_cases he2 : e.2 ∈ W
  · have hmem : e ∈ M.filter (fun g => g.2 ∈ W) := mem_filter.2 ⟨he, he2⟩
    rw [card_erase_of_mem hmem, ite_eq_left he2]
    have := card_pos.2 ⟨e, hmem⟩
    omega
  · have hmem : e ∉ M.filter (fun g => g.2 ∈ W) := fun h => he2 (mem_filter.1 h).2
    rw [erase_eq_of_notMem hmem, ite_eq_right he2]

lemma exists_valid (E : Finset (α × β)) (Δ : ℕ) (hΔ : 0 < Δ) (hle : ∀ e ∈ E, degR E e.2 ≤ Δ)
    (U : Finset α) (hU : ∀ a ∈ U, degL E a = Δ) : ∃ M, Valid E U M := by
  classical
  let t : U → Finset β := fun a => (E.filter (fun e => e.1 = a.1)).image Prod.snd
  have hall : ∀ s : Finset U, #s ≤ #(s.biUnion t) := by
    intro s
    set s' := s.map (Function.Embedding.subtype (· ∈ U)) with hs'
    set F := E.filter (fun e => e.1 ∈ s') with hF
    have h1 : Δ * #s' ≤ #F := by
      apply mul_card_image_le_card_of_maps_to (f := Prod.fst)
      · intro e he
        exact (mem_filter.1 he).2
      · intro a ha
        have haU : a ∈ U := by
          obtain ⟨x, -, rfl⟩ := mem_map.1 ha
          exact x.2
        have hfil : F.filter (fun e => e.1 = a) = E.filter (fun e => e.1 = a) := by
          ext e
          simp only [hF, mem_filter]
          constructor
          · rintro ⟨⟨h1, -⟩, h2⟩
            exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨h1, by rw [h2]; exact ha⟩, h2⟩
        rw [hfil, ← hU a haU, degL]
    have h2 : #F ≤ Δ * #(s.biUnion t) := by
      apply card_le_mul_card_image_of_maps_to (f := Prod.snd)
      · intro e he
        obtain ⟨heE, hes⟩ := mem_filter.1 he
        obtain ⟨x, hx, hxe⟩ := mem_map.1 hes
        exact mem_biUnion.2 ⟨x, hx, mem_image.2 ⟨e, mem_filter.2 ⟨heE, hxe.symm⟩, rfl⟩⟩
      · intro b hb
        obtain ⟨x, -, hb'⟩ := mem_biUnion.1 hb
        obtain ⟨e, he, rfl⟩ := mem_image.1 hb'
        refine le_trans (card_le_card ?_) (hle e (mem_filter.1 he).1)
        intro g hg
        simp only [hF, mem_filter] at hg ⊢
        exact ⟨hg.1.1, hg.2⟩
    have h3 : #s' = #s := card_map _
    have h4 := h1.trans h2
    rw [h3] at h4
    exact Nat.le_of_mul_le_mul_left h4 hΔ
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).1 hall
  refine ⟨(univ : Finset U).image (fun a : U => ((a : α), f a)), ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨a, -, rfl⟩ := mem_image.1 hg
    obtain ⟨e, he, hfe⟩ := mem_image.1 (hft a)
    have hE := mem_filter.1 he
    rw [show ((a : α), f a) = e from Prod.ext hE.2.symm hfe.symm]
    exact hE.1
  · intro g hg h hh hgh
    obtain ⟨a, -, rfl⟩ := mem_image.1 hg
    obtain ⟨a', -, rfl⟩ := mem_image.1 hh
    rw [Subtype.ext hgh]
  · intro g hg h hh hgh
    obtain ⟨a, -, rfl⟩ := mem_image.1 hg
    obtain ⟨a', -, rfl⟩ := mem_image.1 hh
    rw [hfinj hgh]
  · intro g hg
    obtain ⟨a, -, rfl⟩ := mem_image.1 hg
    exact a.2
  · intro a ha
    exact ⟨(a, f ⟨a, ha⟩), mem_image.2 ⟨⟨a, ha⟩, mem_univ _, rfl⟩, rfl⟩

end BKW


module
public import EFL13.BKWMatch
@[expose] public section

/-!
# Onderdeel 1C, deel 2: one peeling step, without explicit alternating paths

Let `U`, `W` be the left/right vertices of maximum degree `Δ`, and let `M` be a valid matching
(saturating `U`, edges at `U`) that covers as many vertices of `W` as possible.
`layer k` is the set of `W`-vertices reached from the `M`-uncovered vertices of `W` by `k`
alternating steps (`w ⟶ a` along any edge with `a ∈ U`, then `a ⟶ partner of a`).
`layer_inv`: every vertex of `layer k` is uncovered by some valid matching of the same score
that agrees with `M` at every edge whose right end is outside `layer k`.
`layer_claim`: by maximality, partners met this way always lie in `W`.
The top sets are `TW` = reached and covered, `TU` = vertices of `U` whose partner is not reached.
-/

open Finset

namespace BKW

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def layer (E M : Finset (α × β)) (W : Finset β) : ℕ → Finset β
  | 0 => W.filter (fun b => ∀ g ∈ M, g.2 ≠ b)
  | k + 1 => layer E M W k ∪
      (M.filter (fun g => g.2 ∈ W ∧ ∃ w ∈ layer E M W k, (g.1, w) ∈ E)).image Prod.snd

lemma layer_zero (E M : Finset (α × β)) (W : Finset β) :
    layer E M W 0 = W.filter (fun b => ∀ g ∈ M, g.2 ≠ b) := rfl

lemma layer_succ (E M : Finset (α × β)) (W : Finset β) (k : ℕ) :
    layer E M W (k + 1) = layer E M W k ∪
      (M.filter (fun g => g.2 ∈ W ∧ ∃ w ∈ layer E M W k, (g.1, w) ∈ E)).image Prod.snd := rfl

lemma layer_sub_W (E M : Finset (α × β)) (W : Finset β) : ∀ k, layer E M W k ⊆ W
  | 0 => filter_subset _ _
  | k + 1 => by
    intro b hb
    rw [layer_succ] at hb
    rcases mem_union.1 hb with hb | hb
    · exact layer_sub_W E M W k hb
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 hb
      exact (mem_filter.1 hg).2.1

lemma layer_mono (E M : Finset (α × β)) (W : Finset β) (k : ℕ) :
    layer E M W k ⊆ layer E M W (k + 1) := by
  rw [layer_succ]; exact subset_union_left

section
variable {E : Finset (α × β)} {U : Finset α} {W : Finset β} {M : Finset (α × β)}

lemma layer_inv (hM : Valid E U M) (k : ℕ) : ∀ w ∈ layer E M W k, ∃ M', Valid E U M' ∧
    score W M' = score W M ∧ (∀ g ∈ M', g.2 ≠ w) ∧ ∀ g ∈ M, g.2 ∉ layer E M W k → g ∈ M' := by
  induction k with
  | zero =>
    intro w hw
    rw [layer_zero] at hw
    exact ⟨M, hM, rfl, (mem_filter.1 hw).2, fun g hg _ => hg⟩
  | succ k ih =>
    intro w hw
    by_cases hwk : w ∈ layer E M W k
    · obtain ⟨M', h1, h2, h3, h4⟩ := ih w hwk
      exact ⟨M', h1, h2, h3, fun g hg hgk => h4 g hg (fun h => hgk (layer_mono E M W k h))⟩
    · have hw' := hw
      rw [layer_succ] at hw'
      rcases mem_union.1 hw' with h | h
      · exact absurd h hwk
      obtain ⟨g, hg, rfl⟩ := mem_image.1 h
      obtain ⟨hgM, hgW, w0, hw0, hgw0⟩ := mem_filter.1 hg
      obtain ⟨M0, hM0, hs0, hfree0, hagree0⟩ := ih w0 hw0
      have hgM0 : g ∈ M0 := hagree0 g hgM hwk
      refine ⟨insert (g.1, w0) (M0.erase g), valid_swap hM0 hgM0 hgw0 hfree0, ?_, ?_, ?_⟩
      · rw [score_swap W hgM0 hfree0 (layer_sub_W E M W k hw0), ite_eq_left hgW, add_zero, hs0]
      · intro h hh
        rcases mem_insert.1 hh with rfl | hh
        · show w0 ≠ g.2
          rintro heq
          rw [heq] at hw0
          exact hwk hw0
        · intro heq
          exact ne_of_mem_erase hh (hM0.2.2.1 _ (mem_of_mem_erase hh) _ hgM0 heq)
      · intro h hh hhk
        have hhk' : h.2 ∉ layer E M W k := fun x => hhk (layer_mono E M W k x)
        have hne : h ≠ g := by
          rintro rfl
          exact hhk hw
        exact mem_insert_of_mem (mem_erase.2 ⟨hne, hagree0 h hh hhk'⟩)

lemma layer_claim (hM : Valid E U M) (hmax : ∀ M', Valid E U M' → score W M' ≤ score W M)
    {k : ℕ} {w : β} (hw : w ∈ layer E M W k) {g : α × β} (hg : g ∈ M) (hgw : (g.1, w) ∈ E) :
    g.2 ∈ layer E M W (k + 1) := by
  have hgW : g.2 ∈ W := by
    by_contra hgW
    obtain ⟨M0, hM0, hs0, hfree0, hagree0⟩ := layer_inv hM k w hw
    have hgM0 : g ∈ M0 := hagree0 g hg (fun h => hgW (layer_sub_W E M W k h))
    have := hmax _ (valid_swap hM0 hgM0 hgw hfree0)
    rw [score_swap W hgM0 hfree0 (layer_sub_W E M W k hw), ite_eq_right hgW, hs0] at this
    omega
  rw [layer_succ]
  exact mem_union_right _ (mem_image.2 ⟨g, mem_filter.2 ⟨hg, hgW, w, hw, hgw⟩, rfl⟩)

end

/-- One peeling step, when some left vertex has maximum degree. -/
theorem peel_core (E : Finset (α × β)) (hU : ∃ e ∈ E, degL E e.1 = maxdeg E) :
    ∃ M TU TW, Peel E (maxdeg E) M TU TW := by
  classical
  set Δ := maxdeg E with hΔdef
  set U := (E.image Prod.fst).filter (fun a => degL E a = Δ) with hUdef
  set W := (E.image Prod.snd).filter (fun b => degR E b = Δ) with hWdef
  obtain ⟨e0, he0, hde0⟩ := hU
  have hΔpos : 0 < Δ := by
    rw [← hde0, degL]
    exact card_pos.2 ⟨e0, mem_filter.2 ⟨he0, rfl⟩⟩
  have hUdeg : ∀ a ∈ U, degL E a = Δ := fun a ha => (mem_filter.1 ha).2
  obtain ⟨M1, hM1⟩ := exists_valid E Δ hΔpos (fun e he => degR_le_maxdeg he) U hUdeg
  obtain ⟨M, hMmem, hmax⟩ := (E.powerset.filter (Valid E U)).exists_max_image (score W)
    ⟨M1, mem_filter.2 ⟨mem_powerset.2 hM1.1, hM1⟩⟩
  have hM : Valid E U M := (mem_filter.1 hMmem).2
  have hmax' : ∀ M', Valid E U M' → score W M' ≤ score W M :=
    fun M' h => hmax M' (mem_filter.2 ⟨mem_powerset.2 h.1, h⟩)
  obtain ⟨hsub, hL, hR, hMU, hsat⟩ := id hM
  let R := W.filter (fun b => ∃ k, b ∈ layer E M W k)
  let TW := R.filter (fun b => ∃ g ∈ M, g.2 = b)
  let TU := U.filter (fun a => ∀ g ∈ M, g.1 = a → g.2 ∉ R)
  have key : ∀ f ∈ E, f.1 ∈ TU → ∀ k, f.2 ∉ layer E M W k := by
    intro f hf hfU k hk
    obtain ⟨hfU', hfR⟩ := mem_filter.1 hfU
    obtain ⟨g, hg, hg1⟩ := hsat f.1 hfU'
    have hgw : (g.1, f.2) ∈ E := by rw [hg1]; exact hf
    have h := layer_claim hM hmax' hk hg hgw
    exact hfR g hg hg1 (mem_filter.2 ⟨layer_sub_W E M W (k + 1) h, k + 1, h⟩)
  refine ⟨M, TU, TW, ⟨hsub, ?_, hL, hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨g, hg, -⟩ := hsat e0.1 (mem_filter.2 ⟨mem_image_of_mem _ he0, hde0⟩)
    exact ⟨g, hg⟩
  · intro e he
    by_cases heR : e.2 ∈ R
    · exact Or.inr (mem_filter.2 ⟨heR, e, he, rfl⟩)
    · exact Or.inl (mem_filter.2 ⟨hMU e he, fun g hg hg1 => by rw [hL g hg e he hg1]; exact heR⟩)
  · intro a ha
    exact hsat a (mem_filter.1 ha).1
  · intro b hb
    exact (mem_filter.1 hb).2
  · intro f hf hfU hfW
    obtain ⟨k, hk⟩ := (mem_filter.1 (mem_filter.1 hfW).1).2
    exact key f hf hfU k hk
  · intro a ha
    exact hUdeg a (mem_filter.1 ha).1
  · intro b hb
    exact (mem_filter.1 (mem_filter.1 (mem_filter.1 hb).1).1).2
  · intro f hf hfU hdeg
    by_contra hcov
    push Not at hcov
    refine key f hf hfU 0 ?_
    rw [layer_zero]
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_image_of_mem _ hf, hdeg⟩, hcov⟩
  · intro f hf _ hdeg
    exact hsat f.1 (mem_filter.2 ⟨mem_image_of_mem _ hf, hdeg⟩)

end BKW


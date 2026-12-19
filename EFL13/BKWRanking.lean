module
public import EFL13.BKWSwap
@[expose] public section

/-!
# Onderdeel 1C: rankings with out-degree `< max(d(u), d(w))`

`exists_goodRank`: by strong induction on `E`. Peel a matching `M` (`peel_exists`), rank
`E \ M` by induction, and lift the keys with `liftKey`: an edge of `M` goes to the top at the
`T`-endpoints and to the bottom elsewhere; the other edges keep their order.
-/

open Finset

namespace BKW

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Injective keys at each vertex, and out-degree at most `max (d u) (d w) - 1`. -/
def GoodRank (E : Finset (α × β)) (p q : α × β → ℕ) : Prop :=
  RankInj E p q ∧ ∀ e ∈ E, outdeg E p q e + 1 ≤ max (degL E e.1) (degR E e.2)

def liftKey {γ : Type*} [DecidableEq γ] (M : Finset (α × β)) (π : α × β → γ) (T : Finset γ) (N : ℕ)
    (p' : α × β → ℕ) (e : α × β) : ℕ :=
  if e ∈ M then (if π e ∈ T then N else 0) else p' e + 1

section Generic
variable {γ : Type*} [DecidableEq γ] (π : α × β → γ) {E M : Finset (α × β)} (T : Finset γ)
  (N : ℕ) (p' : α × β → ℕ)

lemma card_split (hME : M ⊆ E) (P : α × β → Prop) [DecidablePred P] :
    #(E.filter P) = #((E \ M).filter P) + #(M.filter P) := by
  rw [← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint), ← filter_union,
    sdiff_union_of_subset hME]

lemma above_le (k : α × β → ℕ) {e : α × β} (he : e ∈ E) :
    #(E.filter (fun g => π g = π e ∧ k e < k g)) + 1 ≤ #(E.filter (fun g => π g = π e)) := by
  have hmem : e ∈ E.filter (fun g => π g = π e) := mem_filter.2 ⟨he, rfl⟩
  have hsub : E.filter (fun g => π g = π e ∧ k e < k g) ⊆
      (E.filter (fun g => π g = π e)).erase e := by
    intro g hg
    obtain ⟨hgE, hg1, hg2⟩ := mem_filter.1 hg
    exact mem_erase.2 ⟨by rintro rfl; exact lt_irrefl _ hg2, mem_filter.2 ⟨hgE, hg1⟩⟩
  have h1 := card_le_card hsub
  rw [card_erase_of_mem hmem] at h1
  have h2 := card_pos.2 ⟨e, hmem⟩
  omega

variable {π}

omit [DecidableEq α] [DecidableEq β] in
lemma card_M_le (hmatch : ∀ e ∈ M, ∀ f ∈ M, π e = π f → e = f) (c : γ) :
    #(M.filter (fun g => π g = c)) ≤ 1 :=
  card_le_one.2 fun x hx y hy => hmatch x (mem_filter.1 hx).1 y (mem_filter.1 hy).1
    ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)

omit [DecidableEq α] [DecidableEq β] in
lemma card_M_eq (hmatch : ∀ e ∈ M, ∀ f ∈ M, π e = π f → e = f) {c : γ}
    (hc : ∃ e ∈ M, π e = c) : #(M.filter (fun g => π g = c)) = 1 := by
  obtain ⟨e, he, hec⟩ := hc
  have hmem : e ∈ M.filter (fun g => π g = c) := mem_filter.2 ⟨he, hec⟩
  have h1 := card_pos.2 ⟨e, hmem⟩
  have h2 := card_M_le hmatch c
  omega

lemma above_lift (hME : M ⊆ E) (hmatch : ∀ e ∈ M, ∀ f ∈ M, π e = π f → e = f)
    (hcov : ∀ c ∈ T, ∃ e ∈ M, π e = c) (hN : ∀ g ∈ E, p' g + 1 < N) {f : α × β}
    (hf : f ∈ E) (hfM : f ∉ M) :
    #(E.filter (fun g => π g = π f ∧ liftKey M π T N p' f < liftKey M π T N p' g)) =
      #((E \ M).filter (fun g => π g = π f ∧ p' f < p' g)) + (if π f ∈ T then 1 else 0) := by
  rw [card_split hME]
  congr 1
  · congr 1
    apply filter_congr
    intro g hg
    have hgM := (mem_sdiff.1 hg).2
    simp only [liftKey, hgM, hfM, ite_false]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  · by_cases hT : π f ∈ T
    · rw [ite_eq_left hT, ← card_M_eq hmatch (hcov _ hT)]
      congr 1
      apply filter_congr
      intro g hg
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, ?_⟩
        simp only [liftKey, hg, hfM, h, hT, ite_true, ite_false]
        exact hN f hf
    · rw [ite_eq_right hT, card_eq_zero, filter_eq_empty_iff]
      rintro g hg ⟨h1, h2⟩
      simp only [liftKey, hg, hfM, h1, hT, ite_true, ite_false] at h2
      omega

lemma above_top (hmatch : ∀ e ∈ M, ∀ f ∈ M, π e = π f → e = f) (hN : ∀ g ∈ E, p' g + 1 < N)
    {e : α × β} (he : e ∈ M) (hT : π e ∈ T) :
    #(E.filter (fun g => π g = π e ∧ liftKey M π T N p' e < liftKey M π T N p' g)) = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro g hg ⟨h1, h2⟩
  by_cases hgM : g ∈ M
  · obtain rfl := hmatch g hgM e he h1
    exact lt_irrefl _ h2
  · simp only [liftKey, he, hT, hgM, ite_true, ite_false] at h2
    have := hN g hg
    omega

lemma liftKey_inj (hmatch : ∀ e ∈ M, ∀ f ∈ M, π e = π f → e = f)
    (hinj : ∀ e ∈ E \ M, ∀ f ∈ E \ M, π e = π f → p' e = p' f → e = f)
    (hN : ∀ g ∈ E, p' g + 1 < N) :
    ∀ e ∈ E, ∀ f ∈ E, π e = π f → liftKey M π T N p' e = liftKey M π T N p' f → e = f := by
  intro e he f hf h1 h2
  have hNe := hN e he
  have hNf := hN f hf
  by_cases heM : e ∈ M <;> by_cases hfM : f ∈ M
  · exact hmatch e heM f hfM h1
  · simp only [liftKey, heM, hfM, ite_true, ite_false] at h2
    split_ifs at h2
    omega
  · simp only [liftKey, heM, hfM, ite_true, ite_false] at h2
    split_ifs at h2
    omega
  · simp only [liftKey, heM, hfM, ite_false] at h2
    exact hinj e (mem_sdiff.2 ⟨he, heM⟩) f (mem_sdiff.2 ⟨hf, hfM⟩) h1 (by omega)

end Generic

theorem exists_goodRank (E : Finset (α × β)) : ∃ p q, GoodRank E p q := by
  induction E using Finset.strongInduction with
  | H E ih =>
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact ⟨fun _ => 0, fun _ => 0, ⟨by simp, by simp⟩, by simp⟩
  obtain ⟨M, TU, TW, hP⟩ := peel_exists E hE
  obtain ⟨p', q', ⟨hp'inj, hq'inj⟩, hgood'⟩ := ih (E \ M) (sdiff_ssubset hP.sub hP.ne)
  have hN : ∀ g ∈ E, p' g + 1 < E.sup p' + 2 := fun g hg => by
    have := le_sup (f := p') hg; omega
  have hNq : ∀ g ∈ E, q' g + 1 < E.sup q' + 2 := fun g hg => by
    have := le_sup (f := q') hg; omega
  refine ⟨liftKey M Prod.fst TU (E.sup p' + 2) p', liftKey M Prod.snd TW (E.sup q' + 2) q',
    ⟨liftKey_inj TU _ p' hP.matchL hp'inj hN, liftKey_inj TW _ q' hP.matchR hq'inj hNq⟩, ?_⟩
  intro e he
  have hdL := degL_le_maxdeg he
  have hdR := degR_le_maxdeg he
  have aL := above_le Prod.fst (liftKey M Prod.fst TU (E.sup p' + 2) p') he
  have aR := above_le Prod.snd (liftKey M Prod.snd TW (E.sup q' + 2) q') he
  unfold outdeg
  unfold degL degR at *
  rw [le_max_iff]
  by_cases heM : e ∈ M
  · rcases hP.top e heM with hT | hT
    · rw [above_top TU _ p' hP.matchL hN heM hT]
      omega
    · rw [above_top TW _ q' hP.matchR hNq heM hT]
      omega
  have IH := hgood' e (mem_sdiff.2 ⟨he, heM⟩)
  unfold outdeg at IH
  rw [le_max_iff] at IH
  rw [above_lift TU _ p' hP.sub hP.matchL hP.coverU hN he heM,
    above_lift TW _ q' hP.sub hP.matchR hP.coverW hNq he heM]
  have sL := card_split hP.sub (fun g : α × β => g.1 = e.1)
  have sR := card_split hP.sub (fun g : α × β => g.2 = e.2)
  have cL := card_M_le hP.matchL e.1
  have cR := card_M_le hP.matchR e.2
  by_cases hTU : e.1 ∈ TU <;> by_cases hTW : e.2 ∈ TW
  · exact absurd hTW (hP.indep e he hTU)
  · have eL := card_M_eq hP.matchL (hP.coverU _ hTU)
    have dU := hP.degU _ hTU
    have hot : degR E e.2 = maxdeg E → #(M.filter (fun g => g.2 = e.2)) = 1 :=
      fun h => card_M_eq hP.matchR (hP.hotU e he hTU h)
    unfold degL at dU
    unfold degR at hot
    rw [ite_eq_left hTU, ite_eq_right hTW]
    omega
  · have eR := card_M_eq hP.matchR (hP.coverW _ hTW)
    have dW := hP.degW _ hTW
    have hot : degL E e.1 = maxdeg E → #(M.filter (fun g => g.1 = e.1)) = 1 :=
      fun h => card_M_eq hP.matchL (hP.hotW e he hTW h)
    unfold degR at dW
    unfold degL at hot
    rw [ite_eq_right hTU, ite_eq_left hTW]
    omega
  · rw [ite_eq_right hTU, ite_eq_right hTW]
    omega

end BKW


module
public import EFL13.LLCopy1
@[expose] public section

/-!
# One point of full outside degree, five two-line anchors

All ten pairs of `Y` are then outside parts of the anchored lines of `PA`. Pick two slots' worth
of points `u, v` in `Q = Y \ {y0}`, the line `f = {a, u, v}`, and a line `g` through `y0` and a
point `w` of `W = Q \ {u, v}` at a different anchor `b`. The remaining point `y1` of `W` becomes a
double slot for `f` and `g`; the other three anchors use the three other slots (`copy_five`).
-/

open Finset

namespace LL

variable {F : Finset Line} {L : Line}

theorem pal_two (g : Space F) (hL : L ∈ F) (six : (univ \ L).card = 6) {s : P}
    (hs : s ∈ S F L) (five : (PA F L).card = 5) {M : Line} (hM : M ∈ PAL F L) :
    (M \ L).card = 2 := by
  have two := (mem_filter.1 (pal_mem hM)).2.2.2
  obtain ⟨u, hu, v, hv, uv⟩ := one_lt_card.1 (show 1 < (M \ L).card by omega)
  obtain ⟨N, hN, eN⟩ := five_pairs g hL six hs five (pal_sub g six hs hM hu)
    (pal_sub g six hs hM hv) uv
  have uN : u ∈ N := (mem_sdiff.1 (eN ▸ mem_insert_self u {v} : u ∈ N \ L)).1
  have vN : v ∈ N := (mem_sdiff.1 (eN ▸ mem_insert_of_mem (mem_singleton_self v) : v ∈ N \ L)).1
  have := g.eq (mem_filter.1 (pal_mem hM)).1 (mem_filter.1 (pal_mem hN)).1 uv
    (mem_sdiff.1 hu).1 (mem_sdiff.1 hv).1 uN vN
  rw [this, eN, card_pair uv]

theorem copy_five (g : Space F) (hL : L ∈ F) (six : (univ \ L).card = 6) {s : P}
    (hs : s ∈ S F L) (hS1 : ∀ x ∈ S F L, x = s) (M0 : Finset Line) (hM0 : M0 ⊆ Out F L)
    (hm : IsMatch M0) {y0 : P} (h0 : ({s, y0} : Line) ∈ M0) (hy0L : y0 ∉ L) (hy0s : y0 ≠ s)
    (five : (PA F L).card = 5) : ∃ K κ, CopyOK F L M0 K κ := by
  classical
  set Y := (univ \ L).erase s with hY
  set Q := Y.erase y0 with hQ
  have y0Y : y0 ∈ Y := mem_erase.2 ⟨hy0s, mem_sdiff.2 ⟨mem_univ _, hy0L⟩⟩
  have cQ : Q.card = 4 := by
    rw [hQ, card_erase_of_mem y0Y, hY, card_erase_of_mem (mem_filter.1 hs).1, six]
  have QY : ∀ y ∈ Q, y ∈ Y := fun y hy => (mem_erase.1 hy).2
  have Qy0 : ∀ y ∈ Q, y ≠ y0 := fun y hy => (mem_erase.1 hy).1
  obtain ⟨u, hu, v, hv, uv⟩ := one_lt_card.1 (show 1 < Q.card by omega)
  obtain ⟨f, hf, ef⟩ := five_pairs g hL six hs five (QY u hu) (QY v hv) uv
  obtain ⟨a, ha, hfa⟩ := mem_biUnion.1 hf
  have aL : a ∈ L := (mem_filter.1 ha).1
  obtain ⟨f', hf'a, f'f⟩ := exists_mem_ne (s := thru (Anc F L) a)
    (by rw [show (thru (Anc F L) a).card = 2 from (mem_filter.1 ha).2]; omega) f
  have two' := pal_two g hL six hs five (mem_biUnion.2 ⟨a, ha, hf'a⟩)
  set W := (Q.erase u).erase v with hW
  have cW : W.card = 2 := by
    rw [hW, card_erase_of_mem (mem_erase.2 ⟨Ne.symm uv, hv⟩), card_erase_of_mem hu, cQ]
  have WQ : ∀ y ∈ W, y ∈ Q := fun y hy => (mem_erase.1 (mem_erase.1 hy).2).2
  have Wu : ∀ y ∈ W, y ≠ u := fun y hy => (mem_erase.1 (mem_erase.1 hy).2).1
  have Wv : ∀ y ∈ W, y ≠ v := fun y hy => (mem_erase.1 hy).1
  obtain ⟨w, hw, hwf'⟩ : ∃ w ∈ W, ¬ (y0 ∈ f' ∧ w ∈ f') := by
    by_contra hcon
    push Not at hcon
    have sub : insert y0 W ⊆ f' \ L := by
      intro z hz
      rcases mem_insert.1 hz with hz | hz
      · obtain ⟨w, hw⟩ := card_pos.1 (show 0 < W.card by omega)
        rw [hz]; exact mem_sdiff.2 ⟨(hcon w hw).1, hy0L⟩
      · exact mem_sdiff.2 ⟨(hcon z hz).2, (mem_sdiff.1 (mem_erase.1 (QY z (WQ z hz))).2).2⟩
    have := card_le_card sub
    rw [card_insert_of_notMem (fun h => Qy0 y0 (WQ y0 h) rfl), cW, two'] at this
    omega
  obtain ⟨y1, hy1⟩ := card_eq_one.1 (show (W.erase w).card = 1 by
    rw [card_erase_of_mem hw, cW])
  have y1W : y1 ∈ W.erase w := hy1 ▸ mem_singleton_self y1
  have y1w : y1 ≠ w := (mem_erase.1 y1W).1
  have y1Q : y1 ∈ Q := WQ y1 (mem_erase.1 y1W).2
  have y1L : y1 ∉ L := (slot_ok hS1 y1Q).1
  obtain ⟨gl, hg, eg⟩ := five_pairs g hL six hs five y0Y (QY w (WQ w hw))
    (Ne.symm (Qy0 w (WQ w hw)))
  obtain ⟨b, hb, hgb⟩ := mem_biUnion.1 hg
  have pair_two : thru (Anc F L) a = {f, f'} := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz; rcases mem_insert.1 hz with hz | hz
      · rw [hz]; exact hfa
      · rw [mem_singleton.1 hz]; exact hf'a
    · rw [card_pair (Ne.symm f'f), show (thru (Anc F L) a).card = 2 from (mem_filter.1 ha).2]
  have y0g : y0 ∈ gl := (mem_sdiff.1 (eg ▸ mem_insert_self y0 {w} : y0 ∈ gl \ L)).1
  have wg : w ∈ gl := (mem_sdiff.1 (eg ▸ mem_insert_of_mem (mem_singleton_self w) :
    w ∈ gl \ L)).1
  have ab : a ≠ b := by
    rintro rfl
    rw [pair_two] at hgb
    rcases mem_insert.1 hgb with e | e
    · have : y0 ∈ f \ L := mem_sdiff.2 ⟨e ▸ y0g, hy0L⟩
      rw [ef] at this
      rcases mem_insert.1 this with h | h
      · exact Qy0 u hu h.symm
      · exact Qy0 v hv (mem_singleton.1 h).symm
    · rw [mem_singleton.1 e] at y0g wg
      exact hwf' ⟨y0g, wg⟩
  have bL : b ∈ L := (mem_filter.1 hb).1
  have dfg : Disjoint f gl := by
    rw [disjoint_left]
    intro p pf pg
    by_cases pL : p ∈ L
    · have e1 := anchor_unique g hL (mem_thru.1 hfa).1 aL pL (mem_thru.1 hfa).2 pf
      have e2 := anchor_unique g hL (mem_thru.1 hgb).1 bL pL (mem_thru.1 hgb).2 pg
      exact ab (e1.trans e2.symm)
    · have h1 : p ∈ f \ L := mem_sdiff.2 ⟨pf, pL⟩
      have h2 : p ∈ gl \ L := mem_sdiff.2 ⟨pg, pL⟩
      rw [ef] at h1
      rw [eg] at h2
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · exact Qy0 p hu h
      · exact Wu w hw h.symm
      · exact Qy0 p hv h
      · exact Wv w hw h.symm
  set R := ((PA F L).erase a).erase b with hR
  have cR : R.card = 3 := by
    rw [hR, card_erase_of_mem (mem_erase.2 ⟨Ne.symm ab, hb⟩), card_erase_of_mem ha, five]
  set Q' := Q.erase y1 with hQ'
  have cQ' : Q'.card = 3 := by rw [hQ', card_erase_of_mem y1Q, cQ]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card R ≤ Fintype.card Q' by simp only [Fintype.card_coe]; omega)
  have inR : ∀ c ∈ PA F L, c ≠ a → c ≠ b → c ∈ R :=
    fun c hc ca cb => mem_erase.2 ⟨cb, mem_erase.2 ⟨ca, hc⟩⟩
  have Ra : ∀ c ∈ R, c ≠ a := fun c hc => (mem_erase.1 (mem_erase.1 hc).2).1
  have Rb : ∀ c ∈ R, c ≠ b := fun c hc => (mem_erase.1 hc).1
  have RPA : ∀ c ∈ R, c ∈ PA F L := fun c hc => (mem_erase.1 (mem_erase.1 hc).2).2
  let σ : P → P := fun c => if c = a ∨ c = b then y1 else
    if h : c ∈ R then (e ⟨c, h⟩ : P) else s
  have σa : σ a = y1 := by simp [σ]
  have σb : σ b = y1 := by simp [σ]
  have σR : ∀ c (h : c ∈ R), σ c = (e ⟨c, h⟩ : P) := by
    intro c h
    have : ¬ (c = a ∨ c = b) := by rintro (h1 | h1); exact Ra c h h1; exact Rb c h h1
    simp only [σ, this, ↓reduceIte, h, ↓reduceDIte]
  have σQ : ∀ c ∈ PA F L, σ c ∈ Q := by
    intro c hc
    by_cases ca : c = a
    · rw [ca, σa]; exact y1Q
    by_cases cb : c = b
    · rw [cb, σb]; exact y1Q
    rw [σR c (inR c hc ca cb)]
    exact (mem_erase.1 (e ⟨c, inR c hc ca cb⟩).2).2
  have σok := fun c (hc : c ∈ PA F L) => slot_ok hS1 (σQ c hc)
  let B : P → Line := fun c => if c = a then f else if c = b then gl else
    if h : c ∈ PA F L then (exists_avoid g h (σok c h).1).choose else ∅
  have Ba : B a = f := by simp [B]
  have Bb : B b = gl := by simp [B, Ne.symm ab]
  have BR : ∀ c ∈ PA F L, c ≠ a → c ≠ b →
      B c ∈ thru (Anc F L) c ∧ σ c ∉ B c := by
    intro c hc ca cb
    simp only [B, ca, cb, ↓reduceIte, hc, ↓reduceDIte]
    exact (exists_avoid g hc (σok c hc).1).choose_spec
  refine copy_one g hL six hs hS1 M0 hM0 hm h0 (σ := σ) (B := B)
    ⟨filter_subset _ _, hs, ?_, ?_, fun c hc => ⟨(σok c hc).1, (σok c hc).2.1⟩, ?_⟩
    (fun c hc => (σok c hc).2.2)
  · intro c hc
    by_cases ca : c = a
    · rw [ca, Ba]; exact hfa
    by_cases cb : c = b
    · rw [cb, Bb]; exact hgb
    exact (BR c hc ca cb).1
  · intro c hc
    by_cases ca : c = a
    · rw [ca, σa, Ba]
      intro hy1f
      have : y1 ∈ f \ L := mem_sdiff.2 ⟨hy1f, y1L⟩
      rw [ef] at this
      rcases mem_insert.1 this with h | h
      · exact Wu y1 (mem_erase.1 y1W).2 h
      · exact Wv y1 (mem_erase.1 y1W).2 (mem_singleton.1 h)
    by_cases cb : c = b
    · rw [cb, σb, Bb]
      intro hy1g
      have : y1 ∈ gl \ L := mem_sdiff.2 ⟨hy1g, y1L⟩
      rw [eg] at this
      rcases mem_insert.1 this with h | h
      · exact Qy0 y1 y1Q h
      · exact y1w (mem_singleton.1 h)
    exact (BR c hc ca cb).2
  · intro c hc d hd cd eq
    have offR : ∀ x (hx : x ∈ R), σ x ≠ y1 := fun x hx h =>
      (mem_erase.1 (e ⟨x, hx⟩).2).1 ((σR x hx).symm.trans h)
    by_cases ca : c = a <;> by_cases cb : c = b <;> by_cases da : d = a <;> by_cases db : d = b
    all_goals try first
      | exact absurd (ca.trans da.symm) cd
      | exact absurd (cb.trans db.symm) cd
      | exact absurd (ca.symm.trans cb) ab
      | exact absurd (da.symm.trans db) ab
    · rw [ca, db, Ba, Bb]; exact dfg
    · rw [ca, σa] at eq; exact absurd eq.symm (offR d (inR d hd da db))
    · rw [cb, da, Bb, Ba]; exact dfg.symm
    · rw [cb, σb] at eq; exact absurd eq.symm (offR d (inR d hd da db))
    · rw [da, σa] at eq; exact absurd eq (offR c (inR c hc ca cb))
    · rw [db, σb] at eq; exact absurd eq (offR c (inR c hc ca cb))
    · exfalso
      rw [σR c (inR c hc ca cb), σR d (inR d hd da db)] at eq
      exact cd (congrArg Subtype.val (e.injective (Subtype.ext eq)))

end LL


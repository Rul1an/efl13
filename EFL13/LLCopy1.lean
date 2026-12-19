module
public import EFL13.LLPairs
@[expose] public section

/-!
# One point of full outside degree, at most four two-line anchors

Every demand of size two sits at the unique point `s` of full outside degree and at an anchor
of `PA` (`need_two`). The zero matching uses one 2-line `{s, y0}`; the four other 2-lines at `s`
are slots. With at most four anchors in `PA` an injection into the slots gives a slot family
(`copy_small`).
-/

open Finset

namespace LL

variable {F : Finset Line} {L : Line}

theorem need_two (g : Space F) (six : (univ \ L).card = 6) {a x : P} (ha : a ∈ L) (hx : x ∉ L)
    (hp : ({a, x} : Line) ∈ F) (h7 : 7 ≤ r F L a + o F L x) : a ∈ PA F L ∧ x ∈ S F L := by
  have := r_le_two g six ha hx hp
  have := o_le_five g six hx
  exact ⟨mem_filter.2 ⟨ha, by omega⟩, mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hx⟩, by omega⟩⟩

theorem exists_avoid (g : Space F) {a : P} (ha : a ∈ PA F L) {y : P} (hy : y ∉ L) :
    ∃ B ∈ thru (Anc F L) a, y ∉ B := by
  obtain ⟨M, N, ne, e⟩ := card_eq_two.1 (show (thru (Anc F L) a).card = 2 from (mem_filter.1 ha).2)
  have hM : M ∈ thru (Anc F L) a := e ▸ mem_insert_self M {N}
  have hN : N ∈ thru (Anc F L) a := e ▸ mem_insert_of_mem (mem_singleton_self N)
  by_cases yM : y ∈ M
  · refine ⟨N, hN, fun yN => ne ?_⟩
    have aL := (mem_filter.1 ha).1
    exact g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1
      (show a ≠ y from fun e => hy (e ▸ aL)) (mem_thru.1 hM).2 yM (mem_thru.1 hN).2 yN
  · exact ⟨M, hM, yM⟩

/-- The zero matching meets the free point `s` only in `{s, y0}`. -/
theorem zero_at (M0 : Finset Line) (hm : IsMatch M0) {s y0 : P} (h0 : ({s, y0} : Line) ∈ M0) :
    ∀ N ∈ M0, s ∈ N → N = {s, y0} := by
  intro N hN sN
  by_contra ne
  exact disjoint_left.1 (hm N hN _ h0 ne) sN (mem_insert_self _ _)

/-- An empty second family. -/
theorem fam_empty {s : P} (hs : s ∈ S F L) (σ : P → P) (B : P → Line) : Fam F L ∅ s σ B :=
  ⟨empty_subset _, hs, by simp, by simp, by simp, by simp⟩

/-- Copying with one free point once the slot family is fixed. -/
theorem copy_one (g : Space F) (hL : L ∈ F) (six : (univ \ L).card = 6) {s : P}
    (hs : s ∈ S F L) (hS1 : ∀ x ∈ S F L, x = s) (M0 : Finset Line) (hM0 : M0 ⊆ Out F L)
    (hm : IsMatch M0) {y0 : P} (h0 : ({s, y0} : Line) ∈ M0) {σ : P → P} {B : P → Line}
    (f : Fam F L (PA F L) s σ B) (hy0 : ∀ a ∈ PA F L, σ a ≠ y0) :
    ∃ K κ, CopyOK F L M0 K κ := by
  apply copies g hL six M0 hM0 f (fam_empty hs σ B) (by simp) (by simp)
  · intro N hN sN a ha hN'
    rw [zero_at M0 hm h0 N hN sN] at hN'
    rcases mem_insert.1 hN' with e | e
    · exact (f.slot a ha).2 (e ▸ hs)
    · exact hy0 a ha (mem_singleton.1 e)
  · simp
  · intro a ha x hx hp h7
    obtain ⟨haPA, hxS⟩ := need_two g six ha hx hp h7
    exact Or.inl ⟨hS1 x hxS, haPA⟩

/-- The slots at `s`: outside points other than `s` and `y0`. -/
theorem slot_ok {s y0 y : P} (hS1 : ∀ x ∈ S F L, x = s)
    (hy : y ∈ ((univ \ L).erase s).erase y0) : y ∉ L ∧ y ∉ S F L ∧ y ≠ y0 := by
  obtain ⟨y0ne, hy⟩ := mem_erase.1 hy
  obtain ⟨sne, hy⟩ := mem_erase.1 hy
  exact ⟨(mem_sdiff.1 hy).2, fun h => sne (hS1 y h), y0ne⟩

theorem copy_small (g : Space F) (hL : L ∈ F) (six : (univ \ L).card = 6) {s : P}
    (hs : s ∈ S F L) (hS1 : ∀ x ∈ S F L, x = s) (M0 : Finset Line) (hM0 : M0 ⊆ Out F L)
    (hm : IsMatch M0) {y0 : P} (h0 : ({s, y0} : Line) ∈ M0) (hy0L : y0 ∉ L) (hy0s : y0 ≠ s)
    (small : (PA F L).card ≤ 4) : ∃ K κ, CopyOK F L M0 K κ := by
  classical
  set Q := ((univ \ L).erase s).erase y0 with hQ
  have cQ : Q.card = 4 := by
    rw [hQ, card_erase_of_mem (mem_erase.2 ⟨hy0s, mem_sdiff.2 ⟨mem_univ _, hy0L⟩⟩),
      card_erase_of_mem (mem_filter.1 hs).1, six]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (PA F L) ≤ Fintype.card Q by simp only [Fintype.card_coe]; omega)
  let σ : P → P := fun a => if h : a ∈ PA F L then (e ⟨a, h⟩ : P) else s
  have σQ : ∀ a ∈ PA F L, σ a ∈ Q := fun a ha => by simp only [σ, ha, ↓reduceDIte]; exact (e _).2
  have σok : ∀ a ∈ PA F L, σ a ∉ L ∧ σ a ∉ S F L ∧ σ a ≠ y0 :=
    fun a ha => slot_ok hS1 (σQ a ha)
  let B : P → Line := fun a => if h : a ∈ PA F L then
    (exists_avoid g h (σok a h).1).choose else ∅
  have hB : ∀ a ∈ PA F L, B a ∈ thru (Anc F L) a ∧ σ a ∉ B a := fun a ha => by
    simp only [B, ha, ↓reduceDIte]; exact (exists_avoid g ha (σok a ha).1).choose_spec
  refine copy_one g hL six hs hS1 M0 hM0 hm h0
    ⟨filter_subset _ _, hs, fun a ha => (hB a ha).1, fun a ha => (hB a ha).2,
      fun a ha => ⟨(σok a ha).1, (σok a ha).2.1⟩, ?_⟩ (fun a ha => (σok a ha).2.2)
  intro a ha b hb ne eq
  exfalso
  apply ne
  simp only [σ, ha, hb, ↓reduceDIte] at eq
  exact congrArg Subtype.val (e.injective (Subtype.ext eq))

end LL


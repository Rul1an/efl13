module
public import EFL13.LLCopy5
@[expose] public section

/-!
# Two points of full outside degree

Let `S = {s1, s2}` and `Y = X \ S` (four points). Each anchor of `PA` has two anchored lines
whose outside parts split `Y` into two pairs (`pa_split`). Label `Y = {y1, y2, y3, y4}`. For an
anchor `a` let `N1 a` be its line through `y1` and `p a` the partner of `y1` on it. The family at
`s1` copies the other line with slot `p a`; the family at `s2` copies `N1 a` with slot
`next (p a)`, a cyclic shift of `y2, y3, y4`. The zero matching is the single 2-line `{s1, s2}`.
-/

open Finset

namespace LL

variable {F : Finset Line} {L : Line}

theorem pa_split (g : Space F) (six : (univ \ L).card = 6) {s1 s2 : P} (hs1 : s1 ∈ S F L)
    (hs2 : s2 ∈ S F L) (ne : s1 ≠ s2) {a : P} (ha : a ∈ PA F L) :
    (∀ M ∈ thru (Anc F L) a, M \ L ⊆ ((univ \ L).erase s1).erase s2 ∧ (M \ L).card = 2) ∧
      ∀ y ∈ ((univ \ L).erase s1).erase s2, ∃ M ∈ thru (Anc F L) a, y ∈ M := by
  set Y := ((univ \ L).erase s1).erase s2
  have cY : Y.card = 4 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm ne, (mem_filter.1 hs2).1⟩),
      card_erase_of_mem (mem_filter.1 hs1).1, six]
  obtain ⟨M, N, MN, e⟩ := card_eq_two.1 (show (thru (Anc F L) a).card = 2 from (mem_filter.1 ha).2)
  have hM : M ∈ thru (Anc F L) a := e ▸ mem_insert_self M {N}
  have hN : N ∈ thru (Anc F L) a := e ▸ mem_insert_of_mem (mem_singleton_self N)
  have inY : ∀ K ∈ thru (Anc F L) a, K \ L ⊆ Y := by
    intro K hK y hy
    have hKA := (mem_thru.1 hK).1
    refine mem_erase.2 ⟨fun h => free_not_mem g six hs2 hKA (h ▸ (mem_sdiff.1 hy).1),
      mem_erase.2 ⟨fun h => free_not_mem g six hs1 hKA (h ▸ (mem_sdiff.1 hy).1),
        mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hy).2⟩⟩⟩
  have dis : Disjoint (M \ L) (N \ L) := by
    rw [disjoint_left]
    intro y yM yN
    have aL := (mem_filter.1 ha).1
    exact MN (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1
      (show a ≠ y from fun h => (mem_sdiff.1 yM).2 (h ▸ aL)) (mem_thru.1 hM).2
      (mem_sdiff.1 yM).1 (mem_thru.1 hN).2 (mem_sdiff.1 yN).1)
  have twoM := (mem_filter.1 (mem_thru.1 hM).1).2.2.2
  have twoN := (mem_filter.1 (mem_thru.1 hN).1).2.2.2
  have uni := card_le_card (union_subset (inY M hM) (inY N hN))
  rw [card_union_of_disjoint dis, cY] at uni
  refine ⟨fun K hK => ⟨inY K hK, ?_⟩, fun y hy => ?_⟩
  · rw [e] at hK
    rcases mem_insert.1 hK with h | h
    · rw [h]; omega
    · rw [mem_singleton.1 h]; omega
  · by_contra hcon
    push Not at hcon
    have sub : (M \ L) ∪ (N \ L) ⊆ Y.erase y := by
      intro z hz
      refine mem_erase.2 ⟨fun h => ?_, union_subset (inY M hM) (inY N hN) hz⟩
      rcases mem_union.1 hz with hz | hz
      · exact hcon M hM (h ▸ (mem_sdiff.1 hz).1)
      · exact hcon N hN (h ▸ (mem_sdiff.1 hz).1)
    have := card_le_card sub
    rw [card_union_of_disjoint dis, card_erase_of_mem hy, cY] at this
    omega

theorem demand_two (g : Space F) (six : (univ \ L).card = 6) {s1 s2 : P}
    (hs1 : s1 ∈ S F L) (hs2 : s2 ∈ S F L) (ne : s1 ≠ s2)
    (hS2 : ∀ x ∈ S F L, x = s1 ∨ x = s2) : ∀ x ∈ D0 F L, x = s1 ∨ x = s2 := by
  intro x hx
  obtain ⟨hxX, a, aL, hp, h6⟩ := mem_filter.1 hx
  have hxL := (mem_sdiff.1 hxX).2
  by_cases o5 : o F L x = 5
  · exact hS2 x (mem_filter.2 ⟨hxX, o5⟩)
  have := r_le_two g six aL hxL hp
  have := o_le_five g six hxL
  have ha : a ∈ PA F L := mem_filter.2 ⟨aL, by omega⟩
  have xS : x ∉ S F L := fun h => o5 (mem_filter.1 h).2
  have x1 : x ≠ s1 := fun h => xS (h ▸ hs1)
  have x2 : x ≠ s2 := fun h => xS (h ▸ hs2)
  obtain ⟨M, hM, xM⟩ := (pa_split g six hs1 hs2 ne ha).2 x (mem_erase.2 ⟨x2, mem_erase.2 ⟨x1, hxX⟩⟩)
  exact (not_pair g (mem_thru.1 hM).1 aL hxL (mem_thru.1 hM).2 xM hp).elim

theorem copy_two (g : Space F) (hL : L ∈ F) (six : (univ \ L).card = 6) {s1 s2 : P}
    (hs1 : s1 ∈ S F L) (hs2 : s2 ∈ S F L) (ne : s1 ≠ s2)
    (hS2 : ∀ x ∈ S F L, x = s1 ∨ x = s2) : ∃ K κ, CopyOK F L {{s1, s2}} K κ := by
  classical
  set Y := ((univ \ L).erase s1).erase s2 with hY
  have cY : Y.card = 4 := by
    rw [hY, card_erase_of_mem (mem_erase.2 ⟨Ne.symm ne, (mem_filter.1 hs2).1⟩),
      card_erase_of_mem (mem_filter.1 hs1).1, six]
  have Ymem : ∀ y ∈ Y, y ∉ L ∧ y ∉ S F L := by
    intro y hy
    obtain ⟨y2, hy⟩ := mem_erase.1 hy
    obtain ⟨y1, hy⟩ := mem_erase.1 hy
    exact ⟨(mem_sdiff.1 hy).2, fun h => (hS2 y h).elim y1 y2⟩
  obtain ⟨y1, hy1⟩ := card_pos.1 (show 0 < Y.card by omega)
  obtain ⟨y2, y3, y4, h23, h24, h34, eY⟩ := card_eq_three.1
    (show (Y.erase y1).card = 3 by rw [card_erase_of_mem hy1, cY])
  have split := fun a (ha : a ∈ PA F L) => pa_split g six hs1 hs2 ne ha
  let N1 : P → Line := fun a => if h : a ∈ PA F L then ((split a h).2 y1 hy1).choose else ∅
  have hN1 : ∀ a ∈ PA F L, N1 a ∈ thru (Anc F L) a ∧ y1 ∈ N1 a := fun a ha => by
    simp only [N1, ha, ↓reduceDIte]; exact ((split a ha).2 y1 hy1).choose_spec
  have exN2 : ∀ a ∈ PA F L, ∃ M ∈ thru (Anc F L) a, M ≠ N1 a := fun a ha =>
    exists_mem_ne (by rw [show (thru (Anc F L) a).card = 2 from (mem_filter.1 ha).2]; omega) _
  let N2 : P → Line := fun a => if h : a ∈ PA F L then (exN2 a h).choose else ∅
  have hN2 : ∀ a ∈ PA F L, N2 a ∈ thru (Anc F L) a ∧ N2 a ≠ N1 a := fun a ha => by
    simp only [N2, ha, ↓reduceDIte]; exact (exN2 a ha).choose_spec
  have sep12 : ∀ a ∈ PA F L, ∀ y ∉ L, y ∈ N1 a → y ∉ N2 a := by
    intro a ha y hy y1' y2'
    have aL := (mem_filter.1 ha).1
    exact (hN2 a ha).2 (g.eq (mem_filter.1 (mem_thru.1 (hN2 a ha).1).1).1
      (mem_filter.1 (mem_thru.1 (hN1 a ha).1).1).1 (show a ≠ y from fun h => hy (h ▸ aL))
      (mem_thru.1 (hN2 a ha).1).2 y2' (mem_thru.1 (hN1 a ha).1).2 y1')
  let p : P → P := fun a => pick ((N1 a \ L).erase y1)
  have y1L := (Ymem y1 hy1).1
  have hp : ∀ a ∈ PA F L, N1 a \ L = {y1, p a} ∧ p a ∈ Y.erase y1 := by
    intro a ha
    obtain ⟨sub, two⟩ := (split a ha).1 _ (hN1 a ha).1
    have y1N : y1 ∈ N1 a \ L := mem_sdiff.2 ⟨(hN1 a ha).2, y1L⟩
    obtain ⟨q, hq⟩ := card_eq_one.1 (show ((N1 a \ L).erase y1).card = 1 by
      rw [card_erase_of_mem y1N, two])
    have pq : p a = q := by simp only [p, hq, pick_singleton]
    have qmem : q ∈ (N1 a \ L).erase y1 := hq ▸ mem_singleton_self q
    refine ⟨?_, pq ▸ mem_erase.2 ⟨(mem_erase.1 qmem).1, sub (mem_erase.1 qmem).2⟩⟩
    rw [pq, ← insert_erase y1N, hq]
  have pN1 : ∀ a ∈ PA F L, p a ∈ N1 a := by
    intro a ha
    have : p a ∈ N1 a \ L := by rw [(hp a ha).1]; exact mem_insert_of_mem (mem_singleton_self _)
    exact (mem_sdiff.1 this).1
  let nx : P → P := fun q => if q = y2 then y3 else if q = y3 then y4 else y2
  have nxmem : ∀ q ∈ Y.erase y1, nx q ∈ Y.erase y1 ∧ nx q ≠ q := by
    intro q hq
    rw [eY] at hq ⊢
    simp only [mem_insert, mem_singleton] at hq ⊢
    rcases hq with rfl | rfl | rfl <;> simp [nx, h23, h24, h34, Ne.symm h23, Ne.symm h24,
      Ne.symm h34]
  have nxinj : ∀ q ∈ Y.erase y1, ∀ q' ∈ Y.erase y1, nx q = nx q' → q = q' := by
    intro q hq q' hq' e
    rw [eY] at hq hq'
    simp only [mem_insert, mem_singleton] at hq hq'
    rcases hq with rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl <;>
      simp_all [nx, Ne.symm h23, Ne.symm h24, Ne.symm h34]
  have pinj : ∀ a ∈ PA F L, ∀ b ∈ PA F L, p a = p b → a = b := by
    intro a ha b hb e
    have pa := (hp a ha).2
    have pN : p a ∈ N1 b := e ▸ pN1 b hb
    have pNa : p a ∈ N1 a := pN1 a ha
    have same := g.eq (mem_filter.1 (mem_thru.1 (hN1 a ha).1).1).1
      (mem_filter.1 (mem_thru.1 (hN1 b hb).1).1).1 (Ne.symm (mem_erase.1 pa).1)
      (hN1 a ha).2 pNa (hN1 b hb).2 pN
    exact anchor_unique g hL (mem_thru.1 (hN1 a ha).1).1 (mem_filter.1 ha).1 (mem_filter.1 hb).1
      (mem_thru.1 (hN1 a ha).1).2 (same ▸ (mem_thru.1 (hN1 b hb).1).2)
  have hO : ({s1, s2} : Line) ∈ Out F L :=
    (mem_filter.1 (free_out2 g hL six hs1 (mem_sdiff.1 (mem_filter.1 hs2).1).2 (Ne.symm ne))).1
  apply copies g hL six {{s1, s2}} (by simpa using hO)
    (A1 := PA F L) (A2 := PA F L) (σ1 := p) (σ2 := fun a => nx (p a)) (B1 := N2) (B2 := N1)
    ⟨filter_subset _ _, hs1, fun a ha => (hN2 a ha).1,
      fun a ha h => sep12 a ha (p a) (Ymem _ (mem_erase.1 (hp a ha).2).2).1 (pN1 a ha) h,
      fun a ha => Ymem _ (mem_erase.1 (hp a ha).2).2,
      fun a ha b hb ab e => absurd (pinj a ha b hb e) ab⟩
    ⟨filter_subset _ _, hs2, fun a ha => (hN1 a ha).1,
      fun a ha h => by
        have m := nxmem (p a) (hp a ha).2
        have : nx (p a) ∈ N1 a \ L := mem_sdiff.2 ⟨h, (Ymem _ (mem_erase.1 m.1).2).1⟩
        rw [(hp a ha).1] at this
        rcases mem_insert.1 this with e | e
        · exact (mem_erase.1 m.1).1 e
        · exact m.2 (mem_singleton.1 e),
      fun a ha => Ymem _ (mem_erase.1 (nxmem (p a) (hp a ha).2).1).2,
      fun a ha b hb ab e => absurd (pinj a ha b hb (nxinj _ (hp a ha).2 _ (hp b hb).2 e)) ab⟩
    (fun _ _ => ne)
  · intro a ha b hb e
    by_cases ab : a = b
    · subst ab; exact (hN2 a ha).2 e
    · exact ab (anchor_unique g hL (mem_thru.1 (hN2 a ha).1).1 (mem_filter.1 ha).1
        (mem_filter.1 hb).1 (mem_thru.1 (hN2 a ha).1).2 (e ▸ (mem_thru.1 (hN1 b hb).1).2))
  · intro N hN _ a ha h
    rw [mem_singleton.1 hN] at h
    have := Ymem _ (mem_erase.1 (hp a ha).2).2
    rcases mem_insert.1 h with e | e
    · exact this.2 (e ▸ hs1)
    · exact this.2 (mem_singleton.1 e ▸ hs2)
  · intro N hN _ a ha h
    rw [mem_singleton.1 hN] at h
    have := Ymem _ (mem_erase.1 (nxmem (p a) (hp a ha).2).1).2
    rcases mem_insert.1 h with e | e
    · exact this.2 (e ▸ hs1)
    · exact this.2 (mem_singleton.1 e ▸ hs2)
  · intro a ha x hx hp7 h7
    obtain ⟨haPA, hxS⟩ := need_two g six ha hx hp7 h7
    rcases hS2 x hxS with e | e
    · exact Or.inl ⟨e, haPA⟩
    · exact Or.inr ⟨e, haPA⟩

end LL


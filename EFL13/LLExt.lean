module
public import EFL13.LLBasic
@[expose] public section

/-!
# Stelling 2: extension of a precolouring across the cross pairs (via BKW)

`extend`: a proper colouring `c0` of the precoloured lines whose residual lists
`univ \ (cols a ∪ cols x)` have at least `max (degL E a) (degR E x)` colours on every cross pair
extends to a proper colouring of all lines. `extend_long`: if `h + 1 ≤ k` where `|L| = k`,
`|X| = h`, the list condition follows from criterion (C1):
`r a + o x ≤ (h - 1) + |cols a ∩ cols x|`.
-/

open Finset

namespace LL

variable {F : Finset Line} {L : Line}

/-- Lines through an outside point `x`: `α x + o x + 1 ≤ |X|`. -/
theorem outside_budget (g : Space F) {x : P} (hx : x ∉ L) :
    (thru (Anc F L) x).card + o F L x + 1 ≤ (univ \ L).card := by
  have disj : Disjoint (thru (Anc F L) x) (thru (Out F L) x) :=
    disjoint_filter_filter anc_disjoint_out
  unfold o
  rw [← card_union_of_disjoint disj]
  have hxX : x ∈ univ \ L := mem_sdiff.2 ⟨mem_univ _, hx⟩
  rw [← card_erase_add_one hxX]
  apply Nat.add_le_add_right
  have memF : ∀ M ∈ thru (Anc F L) x ∪ thru (Out F L) x, M ∈ F ∧ x ∈ M ∧ 2 ≤ (M \ L).card := by
    intro M hM
    rcases mem_union.1 hM with h | h
    · obtain ⟨h1, h2⟩ := mem_thru.1 h
      exact ⟨(mem_filter.1 h1).1, h2, two_sdiff g (mem_union_left _ h1)⟩
    · obtain ⟨h1, h2⟩ := mem_thru.1 h
      exact ⟨(mem_filter.1 h1).1, h2, two_sdiff g (mem_union_right _ h1)⟩
  apply countVia _ _ (fun M y => y ∈ M)
  · intro M hM
    obtain ⟨-, -, two⟩ := memF M hM
    obtain ⟨y, hy, hyx⟩ := exists_mem_ne (s := M \ L) (by omega) x
    exact ⟨y, mem_erase.2 ⟨hyx, mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hy).2⟩⟩, (mem_sdiff.1 hy).1⟩
  · intro M hM N hN y hy yM yN
    obtain ⟨fM, xM, -⟩ := memF M hM
    obtain ⟨fN, xN, -⟩ := memF N hN
    exact g.eq fM fN (ne_of_mem_erase hy).symm xM yM xN yN

theorem degR_eq {x : P} (hx : x ∉ L) :
    BKW.degR (E F L) x = (L.filter (fun a => ({a, x} : Line) ∈ F)).card := by
  unfold BKW.degR
  have inj : Function.Injective (fun a : P => (a, x)) := fun a b h => (Prod.mk.inj h).1
  rw [← card_image_of_injective _ inj]
  congr 1
  ext ⟨a, y⟩
  simp only [mem_filter, mem_image, mem_E]
  constructor
  · rintro ⟨⟨aL, -, hF⟩, rfl⟩
    exact ⟨a, ⟨aL, hF⟩, rfl⟩
  · rintro ⟨b, ⟨bL, hF⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨⟨bL, hx, hF⟩, rfl⟩

theorem degL_eq {a : P} (ha : a ∈ L) :
    BKW.degL (E F L) a = ((univ \ L).filter (fun y => ({a, y} : Line) ∈ F)).card := by
  unfold BKW.degL
  have inj : Function.Injective (fun y : P => (a, y)) := fun a b h => (Prod.mk.inj h).2
  rw [← card_image_of_injective _ inj]
  congr 1
  ext ⟨b, y⟩
  simp only [mem_filter, mem_image, mem_E, mem_sdiff, mem_univ, true_and]
  constructor
  · rintro ⟨⟨-, yL, hF⟩, rfl⟩
    exact ⟨y, ⟨yL, hF⟩, rfl⟩
  · rintro ⟨z, ⟨zL, hF⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨⟨ha, zL, hF⟩, rfl⟩

/-- An anchored line through `a` and `x` is never the cross pair `{a, x}`. -/
theorem not_pair (g : Space F) {M : Line} (hM : M ∈ Anc F L) {a x : P} (ha : a ∈ L)
    (hx : x ∉ L) (aM : a ∈ M) (xM : x ∈ M) (hp : ({a, x} : Line) ∈ F) : False := by
  have ax : a ≠ x := fun e => hx (e ▸ ha)
  have := g.eq (mem_filter.1 hM).1 hp ax aM xM (mem_insert_self a {x}) (by simp)
  have two := (mem_filter.1 hM).2.2.2
  rw [this] at two
  have : ({a, x} : Line) \ L ⊆ {x} := by
    intro z hz
    obtain ⟨hz, zL⟩ := mem_sdiff.1 hz
    rcases mem_insert.1 hz with rfl | hz
    · exact absurd ha zL
    · exact hz
  have := card_le_card this
  simp at this
  omega

/-- At an outside point `x`: `degR E x + α x ≤ |L|`. -/
theorem right_budget (g : Space F) {x : P} (hx : x ∉ L) :
    BKW.degR (E F L) x + (thru (Anc F L) x).card ≤ L.card := by
  rw [degR_eq hx]
  set A := L.filter (fun a => ({a, x} : Line) ∈ F)
  set B := (thru (Anc F L) x).image (fun M => pick (M ∩ L))
  have meet : ∀ M ∈ thru (Anc F L) x, (M ∩ L).Nonempty := fun M hM =>
    not_disjoint_iff_nonempty_inter.1 (mem_filter.1 (mem_thru.1 hM).1).2.2.1
  have hB : B.card = (thru (Anc F L) x).card := by
    apply card_image_of_injOn
    intro M hM N hN h
    have pM := pick_mem (meet M hM)
    have pN := pick_mem (meet N hN)
    simp only at h
    rw [← h] at pN
    exact g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1
      (show pick (M ∩ L) ≠ x from fun e => hx (e ▸ (mem_inter.1 pM).2)) (mem_inter.1 pM).1 (mem_thru.1 hM).2
      (mem_inter.1 pN).1 (mem_thru.1 hN).2
  have disj : Disjoint A B := by
    rw [disjoint_left]
    intro a haA haB
    obtain ⟨M, hM, rfl⟩ := mem_image.1 haB
    have pM := pick_mem (meet M hM)
    exact not_pair g (mem_thru.1 hM).1 (mem_inter.1 pM).2 hx (mem_inter.1 pM).1
      (mem_thru.1 hM).2 (mem_filter.1 haA).2
  have sub : A ∪ B ⊆ L := by
    intro a ha
    rcases mem_union.1 ha with h | h
    · exact (mem_filter.1 h).1
    · obtain ⟨M, hM, rfl⟩ := mem_image.1 h
      exact (mem_inter.1 (pick_mem (meet M hM))).2
  rw [← hB, ← card_union_of_disjoint disj]
  exact card_le_card sub

/-- At a point `a` of `L`: `degL E a + 2 r a ≤ |X|`. -/
theorem left_budget (g : Space F) {a : P} (ha : a ∈ L) :
    BKW.degL (E F L) a + 2 * r F L a ≤ (univ \ L).card := by
  unfold r
  rw [degL_eq ha]
  set A := (univ \ L).filter (fun y => ({a, y} : Line) ∈ F)
  set T := thru (Anc F L) a
  have inF : ∀ M ∈ T, M ∈ F := fun M hM => (mem_filter.1 (mem_thru.1 hM).1).1
  have pd : (T : Set Line).PairwiseDisjoint (· \ L) := by
    intro M hM N hN ne
    rw [Function.onFun, disjoint_left]
    intro y yM yN
    exact ne (g.eq (inF M hM) (inF N hN) (show a ≠ y from fun e => (mem_sdiff.1 yM).2 (e ▸ ha))
      (mem_thru.1 hM).2 (mem_sdiff.1 yM).1 (mem_thru.1 hN).2 (mem_sdiff.1 yN).1)
  have hsum : 2 * T.card ≤ (T.biUnion (· \ L)).card := by
    rw [card_biUnion pd]
    have := card_nsmul_le_sum T (fun M => (M \ L).card) 2
      (fun M hM => (mem_filter.1 (mem_thru.1 hM).1).2.2.2)
    simpa [mul_comm] using this
  have disj : Disjoint A (T.biUnion (· \ L)) := by
    rw [disjoint_left]
    intro y hyA hyB
    obtain ⟨M, hM, hyM⟩ := mem_biUnion.1 hyB
    exact not_pair g (mem_thru.1 hM).1 ha (mem_sdiff.1 hyM).2 (mem_thru.1 hM).2
      (mem_sdiff.1 hyM).1 (mem_filter.1 hyA).2
  have sub : A ∪ T.biUnion (· \ L) ⊆ univ \ L := by
    intro y hy
    rcases mem_union.1 hy with h | h
    · exact (mem_filter.1 h).1
    · obtain ⟨M, -, hyM⟩ := mem_biUnion.1 h
      exact mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hyM).2⟩
  have := card_le_card sub
  rw [card_union_of_disjoint disj] at this
  omega

/-- The precoloured lines extend over the cross pairs once every residual list is large enough. -/
theorem extend (g : Space F) (hL : L ∈ F) (c0 : Line → Fin 13)
    (proper : ∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c0 M ≠ c0 N)
    (lists : ∀ e ∈ E F L, max (BKW.degL (E F L) e.1) (BKW.degR (E F L) e.2) ≤
      (univ \ (cols F L c0 e.1 ∪ cols F L c0 e.2)).card) :
    ∃ c : ↥F → Fin 13, ∀ M N, M ≠ N → (∃ x, x ∈ M.val ∧ x ∈ N.val) → c M ≠ c N := by
  classical
  obtain ⟨col, hcL, hcp⟩ := BKW.list_edge_colouring (E F L)
    (fun e => univ \ (cols F L c0 e.1 ∪ cols F L c0 e.2)) lists
  have hc0 : ∀ M ∈ Hp F L, ∀ p ∈ M, c0 M ∈ cols F L c0 p := fun M hM p hp =>
    mem_image_of_mem _ (mem_thru.2 ⟨hM, hp⟩)
  refine ⟨fun M => if M.val ∈ Hp F L then c0 M.val
      else col (pick (M.val ∩ L), pick (M.val \ L)), ?_⟩
  rintro ⟨M, hM⟩ ⟨N, hN⟩ ne ⟨x, xM, xN⟩
  change x ∈ M at xM
  change x ∈ N at xN
  have ne' : M ≠ N := fun e => ne (Subtype.ext e)
  by_cases a : M ∈ Hp F L <;> by_cases b : N ∈ Hp F L <;> simp only [a, b, ↓reduceIte]
  · exact proper M a N b ne' (not_disjoint_iff.2 ⟨x, xM, xN⟩)
  · obtain ⟨-, -, eqN, hE⟩ := cross_of_not_hp g hL hN b
    have hl := (mem_sdiff.1 (hcL _ hE)).2
    intro h
    rw [eqN] at xN
    rcases mem_insert.1 xN with rfl | hx
    · exact hl (mem_union_left _ (h ▸ hc0 M a _ xM))
    · rw [mem_singleton.1 hx] at xM
      exact hl (mem_union_right _ (h ▸ hc0 M a _ xM))
  · obtain ⟨-, -, eqM, hE⟩ := cross_of_not_hp g hL hM a
    have hl := (mem_sdiff.1 (hcL _ hE)).2
    intro h
    rw [eqM] at xM
    rcases mem_insert.1 xM with rfl | hx
    · exact hl (mem_union_left _ (h ▸ hc0 N b _ xN))
    · rw [mem_singleton.1 hx] at xN
      exact hl (mem_union_right _ (h ▸ hc0 N b _ xN))
  · obtain ⟨aL, yL, eqM, hEM⟩ := cross_of_not_hp g hL hM a
    obtain ⟨bL, zL, eqN, hEN⟩ := cross_of_not_hp g hL hN b
    apply hcp _ hEM _ hEN
    · intro h
      apply ne'
      rw [eqM, eqN, (Prod.mk.inj h).1, (Prod.mk.inj h).2]
    · rw [eqM] at xM
      rw [eqN] at xN
      rcases mem_insert.1 xM with h1 | h1 <;> rcases mem_insert.1 xN with h2 | h2
      · exact Or.inl (h1.symm.trans h2)
      · rw [mem_singleton.1 h2] at h1
        exact absurd (h1 ▸ aL) zL
      · rw [mem_singleton.1 h1] at h2
        exact absurd (h2 ▸ bL) yL
      · exact Or.inr ((mem_singleton.1 h1).symm.trans (mem_singleton.1 h2))

theorem cols_left (c0 : Line → Fin 13) {a : P} (ha : a ∈ L) :
    (cols F L c0 a).card ≤ r F L a + 1 := by
  refine card_image_le.trans ((card_le_card ?_).trans (card_insert_le L _))
  intro M hM
  obtain ⟨hp, aM⟩ := mem_thru.1 hM
  rcases hp_cases hp with h | h | h
  · rw [h]; exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_thru.2 ⟨h, aM⟩)
  · exact absurd (mem_filter.1 h).2 (not_disjoint_iff.2 ⟨a, aM, ha⟩)

theorem cols_right (c0 : Line → Fin 13) {x : P} (hx : x ∉ L) :
    (cols F L c0 x).card ≤ (thru (Anc F L) x).card + o F L x := by
  refine card_image_le.trans ((card_le_card ?_).trans (card_union_le _ _))
  intro M hM
  obtain ⟨hp, xM⟩ := mem_thru.1 hM
  rcases hp_cases hp with h | h | h
  · exact absurd (h ▸ xM) hx
  · exact mem_union_left _ (mem_thru.2 ⟨h, xM⟩)
  · exact mem_union_right _ (mem_thru.2 ⟨h, xM⟩)

/-- Criterion (C1) for a longest line with at least as many points as outside points. -/
theorem extend_long (g : Space F) (hL : L ∈ F) (hk : (univ \ L).card ≤ L.card)
    (c0 : Line → Fin 13)
    (proper : ∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c0 M ≠ c0 N)
    (C1 : ∀ a ∈ L, ∀ x ∉ L, ({a, x} : Line) ∈ F →
      r F L a + o F L x + 1 ≤ (univ \ L).card + (cols F L c0 a ∩ cols F L c0 x).card) :
    ∃ c : ↥F → Fin 13, ∀ M N, M ≠ N → (∃ x, x ∈ M.val ∧ x ∈ N.val) → c M ≠ c N := by
  apply extend g hL c0 proper
  rintro ⟨a, x⟩ he
  obtain ⟨ha, hx, hp⟩ := mem_E.1 he
  have tot : (univ \ L).card + L.card = 13 := by
    rw [card_sdiff_of_subset (subset_univ L), card_univ, Fintype.card_fin]
    have := card_le_univ L
    simp only [Fintype.card_fin] at this
    omega
  have u := card_union_add_card_inter (cols F L c0 a) (cols F L c0 x)
  have cu : (univ \ (cols F L c0 a ∪ cols F L c0 x)).card =
      13 - (cols F L c0 a ∪ cols F L c0 x).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hA := cols_left (F := F) c0 ha
  have hB := cols_right (F := F) c0 hx
  have hO := outside_budget g hx
  have hR := right_budget g hx
  have hLb := left_budget g ha
  have hC := C1 a ha x hx hp
  simp only
  rw [cu]
  apply max_le <;> omega

end LL


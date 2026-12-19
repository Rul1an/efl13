module
public import EFL13.C9.LLPre
public import EFL13.LLDemand
@[expose] public section

/-!
# Assembly for a six-point line (h = 7)

`assemble6`: let `U` be the unused anchors (no anchored line). Precolour one cross pair
`{a, pm a}` per `a ∈ U` with a shared colour `γ ≠ 0`. A proper colouring `c0` of the precoloured
lines with `c0 L = 0` extends to all lines when
* (G1) no precoloured line through `pm a` has colour `γ`;
* (G2) a point `pm a` of full exterior degree (`α + o = 6`) sees colour `0`;
* (G3) if `U` is nonempty, every point of full exterior degree sees `0` or `γ`;
* (C1) every cross pair `{a, x}` at a used anchor has `r a + o x ≤ 6 + |cols a ∩ cols x|`.
-/

open Finset

namespace LL

variable {F : Finset Line} {L : Line}

def Unused (F : Finset Line) (L : Line) : Finset P := L.filter (fun a => r F L a = 0)

def Pre (F : Finset Line) (L : Line) (pm : P → P) : Finset (P × P) :=
  (Unused F L).image (fun a => (a, pm a))

theorem mem_Pre {pm : P → P} {e : P × P} :
    e ∈ Pre F L pm ↔ ∃ a ∈ Unused F L, e = (a, pm a) := by
  simp [Pre, eq_comm]

theorem no_anc_unused {a : P} (ha : a ∈ Unused F L) {M : Line} (hM : M ∈ Anc F L) :
    a ∉ M := fun aM => by
  have : 0 < r F L a := card_pos.2 ⟨M, mem_thru.2 ⟨hM, aM⟩⟩
  have := (mem_filter.1 ha).2
  omega

theorem assemble6 (g : Space F) (hL : L ∈ F) (seven : (univ \ L).card = 7)
    (c0 : Line → Fin 13) (c0L : c0 L = 0)
    (proper : ∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c0 M ≠ c0 N)
    (γ : Fin 13) (γ0 : γ ≠ 0) (pm : P → P)
    (pmX : ∀ a ∈ Unused F L, pm a ∉ L)
    (pminj : ∀ a ∈ Unused F L, ∀ b ∈ Unused F L, pm a = pm b → a = b)
    (G1 : ∀ a ∈ Unused F L, γ ∉ cols F L c0 (pm a))
    (G2 : ∀ a ∈ Unused F L, (thru (Anc F L) (pm a)).card + o F L (pm a) = 6 →
      (0 : Fin 13) ∈ cols F L c0 (pm a))
    (G3 : (Unused F L).Nonempty → ∀ x ∉ L, (thru (Anc F L) x).card + o F L x = 6 →
      (0 : Fin 13) ∈ cols F L c0 x ∨ γ ∈ cols F L c0 x)
    (C1 : ∀ a ∈ L, 1 ≤ r F L a → ∀ x ∉ L, ({a, x} : Line) ∈ F →
      r F L a + o F L x ≤ 6 + (cols F L c0 a ∩ cols F L c0 x).card) :
    ∃ c : ↥F → Fin 13, ∀ M N, M ≠ N → (∃ x, x ∈ M.val ∧ x ∈ N.val) → c M ≠ c N := by
  classical
  have hLHp : L ∈ Hp F L := mem_filter.2 ⟨hL, Or.inl rfl⟩
  have zero_at : ∀ a ∈ L, (0 : Fin 13) ∈ cols F L c0 a := fun a ha =>
    mem_image.2 ⟨L, mem_thru.2 ⟨hLHp, ha⟩, c0L⟩
  /- colours at the endpoints after adding the precoloured cross pairs -/
  have colsP_sub : ∀ p, colsP F L c0 (Pre F L pm) (fun _ => γ) p ⊆ insert γ (cols F L c0 p) := by
    intro p z hz
    rcases mem_union.1 hz with h | h
    · exact mem_insert_of_mem h
    · obtain ⟨e, -, rfl⟩ := mem_image.1 h; exact mem_insert_self _ _
  have colsP_plain : ∀ p, (∀ a ∈ Unused F L, a ≠ p ∧ pm a ≠ p) →
      colsP F L c0 (Pre F L pm) (fun _ => γ) p ⊆ cols F L c0 p := by
    intro p hp z hz
    rcases mem_union.1 hz with h | h
    · exact h
    · obtain ⟨e, he, -⟩ := mem_image.1 h
      obtain ⟨he, hp'⟩ := mem_filter.1 he
      obtain ⟨a, ha, rfl⟩ := mem_Pre.1 he
      rcases hp' with h1 | h1
      · exact absurd h1 (hp a ha).1
      · exact absurd h1 (hp a ha).2
  have cols_unused : ∀ b ∈ Unused F L, cols F L c0 b ⊆ {0} := by
    intro b hb z hz
    obtain ⟨M, hM, rfl⟩ := mem_image.1 hz
    obtain ⟨hp, bM⟩ := mem_thru.1 hM
    rcases hp_cases hp with h | h | h
    · rw [h, c0L]; exact mem_singleton_self 0
    · exact absurd bM (no_anc_unused hb h)
    · exact absurd (mem_filter.1 h).2 (not_disjoint_iff.2 ⟨b, bM, (mem_filter.1 hb).1⟩)
  have pmE : ∀ a ∈ Unused F L, (a, pm a) ∈ E F L := by
    intro a ha
    have aL := (mem_filter.1 ha).1
    rcases pair_or_anc g hL aL (pmX a ha) with h | ⟨M, hM, aM, -⟩
    · exact mem_E.2 ⟨aL, pmX a ha, h⟩
    · exact absurd aM (no_anc_unused ha hM)
  have degLsub : ∀ b, BKW.degL (E F L \ Pre F L pm) b ≤ BKW.degL (E F L) b := fun b =>
    card_le_card (filter_subset_filter _ sdiff_subset)
  have degRsub : ∀ x, BKW.degR (E F L \ Pre F L pm) x ≤ BKW.degR (E F L) x := fun x =>
    card_le_card (filter_subset_filter _ sdiff_subset)
  have degLpre : ∀ b ∈ Unused F L, BKW.degL (E F L \ Pre F L pm) b + 1 ≤ BKW.degL (E F L) b := by
    intro b hb
    unfold BKW.degL
    rw [← card_insert_of_notMem (s := (E F L \ Pre F L pm).filter (fun e => e.1 = b))
      (a := (b, pm b)) (fun h => (mem_sdiff.1 (mem_filter.1 h).1).2
        (mem_Pre.2 ⟨b, hb, rfl⟩))]
    apply card_le_card
    intro e he
    rcases mem_insert.1 he with rfl | he
    · exact mem_filter.2 ⟨pmE b hb, rfl⟩
    · exact filter_subset_filter _ sdiff_subset he
  have degRpre : ∀ a ∈ Unused F L, BKW.degR (E F L \ Pre F L pm) (pm a) + 1 ≤
      BKW.degR (E F L) (pm a) := by
    intro a ha
    unfold BKW.degR
    rw [← card_insert_of_notMem (s := (E F L \ Pre F L pm).filter (fun e => e.2 = pm a))
      (a := (a, pm a)) (fun h => (mem_sdiff.1 (mem_filter.1 h).1).2
        (mem_Pre.2 ⟨a, ha, rfl⟩))]
    apply card_le_card
    intro e he
    rcases mem_insert.1 he with rfl | he
    · exact mem_filter.2 ⟨pmE a ha, rfl⟩
    · exact filter_subset_filter _ sdiff_subset he
  have sixL : L.card = 6 := by
    have := card_sdiff_of_subset (subset_univ L)
    rw [card_univ, Fintype.card_fin, seven] at this
    have := card_le_univ L
    simp only [Fintype.card_fin] at this
    omega
  have cu : ∀ S : Finset (Fin 13), (univ \ S).card = 13 - S.card := fun S => by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  apply extend_pre g hL c0 (Pre F L pm) (fun _ => γ) proper
  · intro e he f hf ne hadj
    obtain ⟨a, ha, rfl⟩ := mem_Pre.1 he
    obtain ⟨b, hb, rfl⟩ := mem_Pre.1 hf
    exfalso
    apply ne
    rcases hadj with h | h
    · simp only at h; rw [h]
    · simp only at h; rw [pminj a ha b hb h]
  · intro e he M hM h
    obtain ⟨a, ha, rfl⟩ := mem_Pre.1 he
    rcases h with aM | pM
    · rcases hp_cases hM with h | h | h
      · rw [h, c0L]; exact γ0.symm
      · exact absurd aM (no_anc_unused ha h)
      · exact absurd (mem_filter.1 h).2 (not_disjoint_iff.2 ⟨a, aM, (mem_filter.1 ha).1⟩)
    · exact fun e => G1 a ha (e ▸ mem_image_of_mem _ (mem_thru.2 ⟨hM, pM⟩))
  · rintro ⟨b, x⟩ he
    obtain ⟨heE, heP⟩ := mem_sdiff.1 he
    obtain ⟨bL, xL, hp⟩ := mem_E.1 heE
    simp only
    rw [cu]
    have hB := cols_right (F := F) c0 xL
    have hO := outside_budget g xL
    have hR := right_budget g xL
    have hLb := left_budget g bL
    rw [seven] at hO hLb
    rw [sixL] at hR
    have dL := degLsub b
    have dR := degRsub x
    by_cases hb : b ∈ Unused F L
    · have sub : colsP F L c0 (Pre F L pm) (fun _ => γ) b ∪ colsP F L c0 (Pre F L pm) (fun _ => γ) x
          ⊆ insert 0 (insert γ (cols F L c0 x)) := by
        intro z hz
        rcases mem_union.1 hz with h | h
        · rcases mem_insert.1 (colsP_sub b h) with h | h
          · rw [h]; exact mem_insert_of_mem (mem_insert_self _ _)
          · rw [mem_singleton.1 (cols_unused b hb h)]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (colsP_sub x h)
      have small : (insert 0 (insert γ (cols F L c0 x))).card ≤ 7 := by
        by_cases full : (thru (Anc F L) x).card + o F L x = 6
        · by_cases pre : ∃ a ∈ Unused F L, pm a = x
          · obtain ⟨a, ha, rfl⟩ := pre
            rw [insert_eq_of_mem (mem_insert_of_mem (G2 a ha full))]
            exact (card_insert_le _ _).trans (by omega)
          · rcases G3 ⟨b, hb⟩ x xL full with h | h
            · rw [insert_eq_of_mem (mem_insert_of_mem h)]
              exact (card_insert_le _ _).trans (by omega)
            · rw [insert_eq_of_mem h]
              exact (card_insert_le _ _).trans (by omega)
        · exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1 |>.trans
            (by omega))
      have := card_le_card sub
      have dLb := degLpre b hb
      have r0 : r F L b = 0 := (mem_filter.1 hb).2
      apply max_le <;> omega
    · have rpos : 1 ≤ r F L b := by
        by_contra h; exact hb (mem_filter.2 ⟨bL, by omega⟩)
      have hA := cols_left (F := F) c0 bL
      have hC := C1 b bL rpos x xL hp
      have plainb := colsP_plain b (fun a ha => ⟨fun e => hb (e ▸ ha), fun e => pmX a ha (e ▸ bL)⟩)
      have u := card_union_add_card_inter (cols F L c0 b) (cols F L c0 x)
      by_cases pre : ∃ a ∈ Unused F L, pm a = x
      · obtain ⟨a, ha, hax⟩ := pre
        have dRp := degRpre a ha
        rw [hax] at dRp
        have sub : colsP F L c0 (Pre F L pm) (fun _ => γ) b ∪
            colsP F L c0 (Pre F L pm) (fun _ => γ) x ⊆ insert γ (cols F L c0 b ∪ cols F L c0 x) := by
          intro z hz
          rcases mem_union.1 hz with h | h
          · exact mem_insert_of_mem (mem_union_left _ (plainb h))
          · rcases mem_insert.1 (colsP_sub x h) with h | h
            · rw [h]; exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_union_right _ h)
        have c1 := (card_le_card sub).trans (card_insert_le _ _)
        have extra : r F L b = 1 → (thru (Anc F L) x).card + o F L x = 6 →
            1 ≤ (cols F L c0 b ∩ cols F L c0 x).card := by
          intro _ full
          rw [← hax] at full
          have := G2 a ha full
          rw [hax] at this
          exact card_pos.2 ⟨0, mem_inter.2 ⟨zero_at b bL, this⟩⟩
        by_cases r1 : r F L b = 1
        · by_cases full : (thru (Anc F L) x).card + o F L x = 6
          · have := extra r1 full
            apply max_le <;> omega
          · apply max_le <;> omega
        · apply max_le <;> omega
      · push Not at pre
        have plainx := colsP_plain x (fun a ha => ⟨fun e => xL (e ▸ (mem_filter.1 ha).1), pre a ha⟩)
        have sub : colsP F L c0 (Pre F L pm) (fun _ => γ) b ∪
            colsP F L c0 (Pre F L pm) (fun _ => γ) x ⊆ cols F L c0 b ∪ cols F L c0 x :=
          union_subset_union plainb plainx
        have := card_le_card sub
        apply max_le <;> omega

end LL


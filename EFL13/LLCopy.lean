module
public import EFL13.LLFree
@[expose] public section

/-!
# Copy classes at points of full outside degree

A slot family for a free point `s` assigns to each two-line anchor `a ∈ A` a slot `σ a` and one
anchored line `B a` through `a` missing the slot. The class of a slot `y` is the outside 2-line
`{s, y}` together with the lines `B a` with `σ a = y`; it gets colour `col L j y`. Then every
anchored line `B a` shares its colour with a line through `s` (`copies`).
-/

open Finset

namespace LL

variable {F : Finset Line} {L : Line}

/-- The data `assemble` needs besides the zero matching. -/
def CopyOK (F : Finset Line) (L : Line) (M0 K : Finset Line) (κ : Line → Fin 13) : Prop :=
  K ⊆ (Hp F L).erase L ∧ Disjoint K M0 ∧ (∀ M ∈ K, κ M ≠ 0) ∧
    (∀ M ∈ K, ∀ N ∈ K, Conf M N → κ M ≠ κ N) ∧
    ∀ a ∈ L, ∀ x ∉ L, ({a, x} : Line) ∈ F → 7 ≤ r F L a + o F L x →
      ∃ M ∈ K, ∃ N ∈ K, a ∈ M ∧ x ∈ N ∧ κ M = κ N

structure Fam (F : Finset Line) (L : Line) (A : Finset P) (s : P) (σ : P → P) (B : P → Line) :
    Prop where
  sub : A ⊆ L
  free : s ∈ S F L
  line : ∀ a ∈ A, B a ∈ thru (Anc F L) a
  avoid : ∀ a ∈ A, σ a ∉ B a
  slot : ∀ a ∈ A, σ a ∉ L ∧ σ a ∉ S F L
  coll : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → σ a = σ b → Disjoint (B a) (B b)

/-- An anchored line has a single point on `L`. -/
theorem anchor_unique (g : Space F) (hL : L ∈ F) {M : Line} (hM : M ∈ Anc F L) {a b : P}
    (ha : a ∈ L) (hb : b ∈ L) (aM : a ∈ M) (bM : b ∈ M) : a = b := by
  have := meet_le g hL (mem_filter.1 hM).1 (mem_filter.1 hM).2.1
  exact card_le_one.1 this a (mem_inter.2 ⟨aM, ha⟩) b (mem_inter.2 ⟨bM, hb⟩)

theorem free_not_mem (g : Space F) (six : (univ \ L).card = 6) {s : P} (hs : s ∈ S F L)
    {M : Line} (hM : M ∈ Anc F L) : s ∉ M :=
  no_anc g six (mem_sdiff.1 (mem_filter.1 hs).1).2 (mem_filter.1 hs).2 M hM

theorem pair_ne_anc (g : Space F) (six : (univ \ L).card = 6) {s y : P} (hs : s ∈ S F L)
    {M : Line} (hM : M ∈ Anc F L) : ({s, y} : Line) ≠ M := fun e =>
  free_not_mem g six hs hM (e ▸ mem_insert_self s {y})

def famCls (A : Finset P) (s : P) (σ : P → P) (B : P → Line) (y : P) : Finset Line :=
  insert {s, y} ((A.filter (σ · = y)).image B)

theorem mem_famCls {A : Finset P} {s : P} {σ : P → P} {B : P → Line} {y : P} {M : Line} :
    M ∈ famCls A s σ B y ↔ M = {s, y} ∨ ∃ a ∈ A, σ a = y ∧ B a = M := by
  simp [famCls, and_assoc]

/-- Inside one class the lines are pairwise disjoint. -/
theorem famCls_inner (g : Space F) (six : (univ \ L).card = 6) {A : Finset P} {s : P}
    {σ : P → P} {B : P → Line} (h : Fam F L A s σ B) (y : P) :
    ∀ M ∈ famCls A s σ B y, ∀ N ∈ famCls A s σ B y, M ≠ N → Disjoint M N := by
  have side : ∀ a ∈ A, σ a = y → Disjoint ({s, y} : Line) (B a) := by
    intro a ha e
    rw [disjoint_left]
    intro z hz zB
    rcases mem_insert.1 hz with hz | hz
    · exact free_not_mem g six h.free (mem_thru.1 (h.line a ha)).1 (hz ▸ zB)
    · rw [mem_singleton.1 hz, ← e] at zB; exact h.avoid a ha zB
  intro M hM N hN ne
  rcases mem_famCls.1 hM with hM | ⟨a, ha, ea, rfl⟩ <;>
    rcases mem_famCls.1 hN with hN | ⟨b, hb, eb, rfl⟩
  · exact absurd (hM.trans hN.symm) ne
  · rw [hM]; exact side b hb eb
  · rw [hN]; exact (side a ha ea).symm
  · have ab : a ≠ b := fun e => ne (e ▸ rfl)
    exact h.coll a ha b hb ab (ea.trans eb.symm)

theorem out_ne_L (six : (univ \ L).card = 6) {M : Line} (hM : M ∈ Out F L) : M ≠ L := by
  intro e
  have : L.card = 7 := by
    have := card_sdiff_of_subset (subset_univ L)
    rw [card_univ, Fintype.card_fin, six] at this
    have := card_le_univ L
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨p, hp⟩ := card_pos.1 (show 0 < L.card by omega)
  exact disjoint_left.1 (mem_filter.1 hM).2 (e ▸ hp) hp

theorem copies (g : Space F) (hL : L ∈ F) (six : (univ \ L).card = 6)
    (M0 : Finset Line) (hM0 : M0 ⊆ Out F L)
    {A1 A2 : Finset P} {s1 s2 : P} {σ1 σ2 : P → P} {B1 B2 : P → Line}
    (f1 : Fam F L A1 s1 σ1 B1) (f2 : Fam F L A2 s2 σ2 B2)
    (sep : ∀ b ∈ A2, s1 ≠ s2) (cross : ∀ a ∈ A1, ∀ b ∈ A2, B1 a ≠ B2 b)
    (zero1 : ∀ N ∈ M0, s1 ∈ N → ∀ a ∈ A1, σ1 a ∉ N)
    (zero2 : ∀ N ∈ M0, s2 ∈ N → ∀ a ∈ A2, σ2 a ∉ N)
    (need : ∀ a ∈ L, ∀ x ∉ L, ({a, x} : Line) ∈ F → 7 ≤ r F L a + o F L x →
      (x = s1 ∧ a ∈ A1) ∨ (x = s2 ∧ a ∈ A2)) :
    ∃ K κ, CopyOK F L M0 K κ := by
  classical
  let I : Finset (ℕ × P) :=
    (A1.image σ1).image (fun y => (0, y)) ∪ (A2.image σ2).image (fun y => (1, y))
  let cls : ℕ × P → Finset Line := fun i =>
    if i.1 = 0 then famCls A1 s1 σ1 B1 i.2 else famCls A2 s2 σ2 B2 i.2
  have memI : ∀ i ∈ I, (i.1 = 0 ∧ ∃ a ∈ A1, σ1 a = i.2) ∨ (i.1 = 1 ∧ ∃ a ∈ A2, σ2 a = i.2) := by
    intro i hi
    rcases mem_union.1 hi with h | h
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
      exact Or.inl ⟨rfl, a, ha, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
      exact Or.inr ⟨rfl, a, ha, rfl⟩
  have slotI : ∀ i ∈ I, i.1 ≤ 1 ∧ i.2 ∉ L ∧ i.2 ∉ S F L := by
    intro i hi
    rcases memI i hi with ⟨h, a, ha, e⟩ | ⟨h, a, ha, e⟩
    · rw [← e]; exact ⟨by omega, f1.slot a ha⟩
    · rw [← e]; exact ⟨by omega, f2.slot a ha⟩
  have sameFam : ∀ {A : Finset P} {s : P} {σ : P → P} {B : P → Line}, Fam F L A s σ B →
      ∀ y y', y ≠ y' → y ∉ S F L → Disjoint (famCls A s σ B y) (famCls A s σ B y') := by
    intro A s σ B h y y' ne yS
    rw [disjoint_left]
    intro M hM hM'
    rcases mem_famCls.1 hM with e | ⟨a, ha, ea, rfl⟩ <;>
      rcases mem_famCls.1 hM' with e' | ⟨b, hb, eb, e'⟩
    · have : y ∈ ({s, y'} : Line) := e' ▸ e ▸ mem_insert_of_mem (mem_singleton_self y)
      rcases mem_insert.1 this with h1 | h1
      · exact yS (h1 ▸ h.free)
      · exact ne (mem_singleton.1 h1)
    · exact pair_ne_anc g six h.free (mem_thru.1 (h.line b hb)).1 (e.symm.trans e'.symm)
    · exact pair_ne_anc g six h.free (mem_thru.1 (h.line a ha)).1 e'.symm
    · have hBa := mem_thru.1 (h.line a ha)
      have hBb := mem_thru.1 (h.line b hb)
      have ab := anchor_unique g hL hBa.1 (h.sub ha) (h.sub hb) hBa.2 (e' ▸ hBb.2)
      exact ne (ea.symm.trans ((congrArg σ ab).trans eb))
  obtain ⟨κ, hκ, h0, hc⟩ := classes I cls (fun i => col L i.1 i.2)
    (by
      intro i hi j hj e
      obtain ⟨hi1, hi2, -⟩ := slotI i hi
      obtain ⟨hj1, hj2, -⟩ := slotI j hj
      obtain ⟨e1, e2⟩ := col_inj six hi1 hj1 hi2 hj2 e
      exact Prod.ext e1 e2)
    (fun i hi => col_ne_zero six (slotI i hi).1 (slotI i hi).2.1)
    (by
      intro i hi j hj ne
      rcases memI i hi with ⟨ei, -⟩ | ⟨ei, a, ha, -⟩ <;>
        rcases memI j hj with ⟨ej, -⟩ | ⟨ej, b, hb, -⟩
      · simp only [cls, ei, ej, ↓reduceIte]
        exact sameFam f1 _ _ (fun e => ne (Prod.ext (ei.trans ej.symm) e)) (slotI i hi).2.2
      · simp only [cls, ei, ej, ↓reduceIte, one_ne_zero]
        rw [disjoint_left]
        intro M hM hM'
        rcases mem_famCls.1 hM with e | ⟨a', ha', -, rfl⟩ <;>
          rcases mem_famCls.1 hM' with e' | ⟨b', hb', -, e'⟩
        · have : s1 ∈ ({s2, j.2} : Line) := e' ▸ e ▸ mem_insert_self s1 _
          rcases mem_insert.1 this with h1 | h1
          · exact sep b hb h1
          · exact (slotI j hj).2.2 (mem_singleton.1 h1 ▸ f1.free)
        · exact pair_ne_anc g six f1.free (mem_thru.1 (f2.line b' hb')).1 (e.symm.trans e'.symm)
        · exact pair_ne_anc g six f2.free (mem_thru.1 (f1.line a' ha')).1 e'.symm
        · exact cross a' ha' b' hb' e'.symm
      · simp only [cls, ei, ej, ↓reduceIte, one_ne_zero]
        rw [disjoint_left]
        intro M hM hM'
        rcases mem_famCls.1 hM with e | ⟨a', ha', -, rfl⟩ <;>
          rcases mem_famCls.1 hM' with e' | ⟨b', hb', -, e'⟩
        · have : s2 ∈ ({s1, j.2} : Line) := e' ▸ e ▸ mem_insert_self s2 _
          rcases mem_insert.1 this with h1 | h1
          · exact sep a ha h1.symm
          · exact (slotI j hj).2.2 (mem_singleton.1 h1 ▸ f2.free)
        · exact pair_ne_anc g six f2.free (mem_thru.1 (f1.line b' hb')).1 (e.symm.trans e'.symm)
        · exact pair_ne_anc g six f1.free (mem_thru.1 (f2.line a' ha')).1 e'.symm
        · exact cross b' hb' a' ha' e'
      · simp only [cls, ei, ej, ↓reduceIte, one_ne_zero]
        exact sameFam f2 _ _ (fun e => ne (Prod.ext (ei.trans ej.symm) e)) (slotI i hi).2.2)
    (by
      intro i hi
      rcases memI i hi with ⟨ei, -⟩ | ⟨ei, -⟩
      · simp only [cls, ei, ↓reduceIte]; exact famCls_inner g six f1 i.2
      · simp only [cls, ei, ↓reduceIte, one_ne_zero]; exact famCls_inner g six f2 i.2)
  refine ⟨I.biUnion cls, κ, ?_, ?_, h0, hc, ?_⟩
  · intro M hM
    obtain ⟨i, hi, hMi⟩ := mem_biUnion.1 hM
    have pairIn : ∀ s y, s ∈ S F L → y ∉ L → y ∉ S F L → ({s, y} : Line) ∈ (Hp F L).erase L := by
      intro s y hs hy yS
      have hO := (mem_filter.1 (free_out2 g hL six hs hy (fun e => yS (e ▸ hs)))).1
      exact mem_erase.2 ⟨out_ne_L six hO, out_subset_hp g hO⟩
    have ancIn : ∀ {A s σ B}, Fam F L A s σ B → ∀ a ∈ A, B a ∈ (Hp F L).erase L := by
      intro A s σ B h a ha
      have hA := (mem_thru.1 (h.line a ha)).1
      exact mem_erase.2 ⟨(mem_filter.1 hA).2.1, anc_subset_hp hA⟩
    rcases memI i hi with ⟨ei, -⟩ | ⟨ei, -⟩
    · simp only [cls, ei, ↓reduceIte] at hMi
      rcases mem_famCls.1 hMi with e | ⟨a, ha, -, rfl⟩
      · rw [e]; exact pairIn _ _ f1.free (slotI i hi).2.1 (slotI i hi).2.2
      · exact ancIn f1 a ha
    · simp only [cls, ei, ↓reduceIte, one_ne_zero] at hMi
      rcases mem_famCls.1 hMi with e | ⟨a, ha, -, rfl⟩
      · rw [e]; exact pairIn _ _ f2.free (slotI i hi).2.1 (slotI i hi).2.2
      · exact ancIn f2 a ha
  · rw [disjoint_left]
    intro M hM hM0'
    obtain ⟨i, hi, hMi⟩ := mem_biUnion.1 hM
    have notAnc : ∀ {A s σ B}, Fam F L A s σ B → ∀ a ∈ A, B a ∉ M0 := fun h a ha h0 =>
      disjoint_left.1 anc_disjoint_out (mem_thru.1 (h.line a ha)).1 (hM0 h0)
    rcases memI i hi with ⟨ei, a, ha, ea⟩ | ⟨ei, a, ha, ea⟩
    · simp only [cls, ei, ↓reduceIte] at hMi
      rcases mem_famCls.1 hMi with e | ⟨b, hb, -, rfl⟩
      · rw [e] at hM0'
        exact zero1 _ hM0' (mem_insert_self _ _) a ha (ea ▸ by simp)
      · exact notAnc f1 b hb hM0'
    · simp only [cls, ei, ↓reduceIte, one_ne_zero] at hMi
      rcases mem_famCls.1 hMi with e | ⟨b, hb, -, rfl⟩
      · rw [e] at hM0'
        exact zero2 _ hM0' (mem_insert_self _ _) a ha (ea ▸ by simp)
      · exact notAnc f2 b hb hM0'
  · intro a ha x hx hp h7
    rcases need a ha x hx hp h7 with ⟨rfl, haA⟩ | ⟨rfl, haA⟩
    · have hi : ((0 : ℕ), σ1 a) ∈ I :=
        mem_union_left _ (mem_image.2 ⟨σ1 a, mem_image_of_mem _ haA, rfl⟩)
      have hM : B1 a ∈ cls (0, σ1 a) := by
        simp only [cls, ↓reduceIte]; exact mem_famCls.2 (Or.inr ⟨a, haA, rfl, rfl⟩)
      have hN : ({x, σ1 a} : Line) ∈ cls (0, σ1 a) := by
        simp only [cls, ↓reduceIte]; exact mem_famCls.2 (Or.inl rfl)
      exact ⟨B1 a, mem_biUnion.2 ⟨_, hi, hM⟩, {x, σ1 a}, mem_biUnion.2 ⟨_, hi, hN⟩,
        (mem_thru.1 (f1.line a haA)).2, mem_insert_self _ _,
        (hκ _ hi _ hM).trans (hκ _ hi _ hN).symm⟩
    · have hi : ((1 : ℕ), σ2 a) ∈ I :=
        mem_union_right _ (mem_image.2 ⟨σ2 a, mem_image_of_mem _ haA, rfl⟩)
      have hM : B2 a ∈ cls (1, σ2 a) := by
        simp only [cls, ↓reduceIte, one_ne_zero]; exact mem_famCls.2 (Or.inr ⟨a, haA, rfl, rfl⟩)
      have hN : ({x, σ2 a} : Line) ∈ cls (1, σ2 a) := by
        simp only [cls, ↓reduceIte, one_ne_zero]; exact mem_famCls.2 (Or.inl rfl)
      exact ⟨B2 a, mem_biUnion.2 ⟨_, hi, hM⟩, {x, σ2 a}, mem_biUnion.2 ⟨_, hi, hN⟩,
        (mem_thru.1 (f2.line a haA)).2, mem_insert_self _ _,
        (hκ _ hi _ hM).trans (hκ _ hi _ hN).symm⟩

end LL


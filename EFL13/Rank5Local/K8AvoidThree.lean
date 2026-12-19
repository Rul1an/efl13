module
public import Mathlib.Tactic
public import EFL13.Rank5Local.K8LineCount
@[expose] public section
set_option linter.unusedSectionVars false

namespace EFLFreeFactor
open Finset

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Een matching uit toegestane kanten. -/
def IsMatch (ends : E → Finset V) (ok : E → Prop) (M : Finset E) : Prop :=
  (∀ e ∈ M, ok e) ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (ends e) (ends f)

/-- Een kant die de gedekte punten mijdt, breidt de matching uit. -/
theorem extend {ends : E → Finset V} {ok : E → Prop} {M : Finset E} (hM : IsMatch ends ok M)
    {e : E} (he : ok e) (ne : (ends e).Nonempty) (dis : Disjoint (ends e) (M.biUnion ends)) :
    e ∉ M ∧ IsMatch ends ok (insert e M) := by
  have notin : e ∉ M := by
    intro h
    obtain ⟨x, hx⟩ := ne
    exact disjoint_left.mp dis hx (mem_biUnion.mpr ⟨e, h, hx⟩)
  refine ⟨notin, ?_, ?_⟩
  · intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · exact he
    · exact hM.1 f hf
  · intro f hf g hg fg
    rcases mem_insert.mp hf with fe | fm
    · subst f
      rcases mem_insert.mp hg with ge | gm
      · exact (fg ge.symm).elim
      · exact disjoint_of_subset_right (subset_biUnion_of_mem ends gm) dis
    · rcases mem_insert.mp hg with ge | gm
      · subst g
        exact (disjoint_of_subset_right (subset_biUnion_of_mem ends fm) dis).symm
      · exact hM.2 f fm g gm fg

/-- **Vrije factor.** Op 8 punten, met kanten als paren en minimumgraad 4 in de toegestane
kanten, is er een perfecte matching. -/
theorem perfect_avoiding (ends : E → Finset V) (inj : Function.Injective ends)
    (two : ∀ e, (ends e).card = 2) (card8 : Fintype.card V = 8)
    (ok : E → Prop) [DecidablePred ok]
    (deg : ∀ u, 4 ≤ (univ.filter (fun e => ok e ∧ u ∈ ends e)).card) :
    ∃ M : Finset E, M.card = 4 ∧ IsMatch ends ok M ∧ M.biUnion ends = univ := by
  classical
  obtain ⟨M, hMs, hmax⟩ := (univ.filter (IsMatch ends ok)).exists_max_image Finset.card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [IsMatch]⟩⟩
  have hM : IsMatch ends ok M := (mem_filter.mp hMs).2
  have big (M' : Finset E) (h : IsMatch ends ok M') : M'.card ≤ M.card :=
    hmax M' (mem_filter.mpr ⟨mem_univ _, h⟩)
  have endsNe (e : E) : (ends e).Nonempty := card_pos.mp (by rw [two e]; norm_num)
  have dis : ((M : Set E)).PairwiseDisjoint ends := by
    intro a ha b hb ne
    exact hM.2 a ha b hb ne
  have cvCard : (M.biUnion ends).card = 2 * M.card := by
    rw [card_biUnion dis, sum_congr rfl (fun e _ => two e), sum_const, smul_eq_mul, mul_comm]
  have cvLe : (M.biUnion ends).card ≤ 8 := card8 ▸ card_le_univ _
  by_cases four : M.card = 4
  · refine ⟨M, four, hM, ?_⟩
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, card8, cvCard, four]
  exfalso
  have three : M.card ≤ 3 := by omega
  -- twee ongedekte punten
  have unc : 1 < (univ \ M.biUnion ends).card := by
    have h := card_sdiff_add_card_eq_card (subset_univ (M.biUnion ends))
    rw [card_univ, card8] at h
    omega
  obtain ⟨u, hu, v, hv, uv⟩ := one_lt_card.mp unc
  have hu' : u ∉ M.biUnion ends := (mem_sdiff.mp hu).2
  have hv' : v ∉ M.biUnion ends := (mem_sdiff.mp hv).2
  have pairOf (e : E) {a b : V} (ha : a ∈ ends e) (hb : b ∈ ends e) (ab : a ≠ b) :
      ends e = {a, b} :=
    (eq_of_subset_of_card_le (by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ha
      · rw [mem_singleton.mp hz]; exact hb) (by rw [two e, card_pair ab])).symm
  -- (1) de andere eindpunten van een ongedekt punt zijn gedekt
  have otherCov (a : V) (ha : a ∉ M.biUnion ends) (e : E) (he : ok e) (hae : a ∈ ends e)
      (w : V) (hw : w ∈ ends e) (ne : w ≠ a) : w ∈ M.biUnion ends := by
    by_contra hwc
    have d : Disjoint (ends e) (M.biUnion ends) := by
      rw [pairOf e hae hw ne.symm]
      apply disjoint_left.mpr
      intro z hz hzc
      rcases mem_insert.mp hz with rfl | hz
      · exact ha hzc
      · rw [mem_singleton.mp hz] at hzc; exact hwc hzc
    obtain ⟨notin, hM'⟩ := extend hM he (endsNe e) d
    have h := big _ hM'
    rw [card_insert_of_notMem notin] at h
    omega
  -- toegestane buren binnen een gematchte kant
  obtain ⟨W, hW⟩ : ∃ W : V → E → Finset V,
      ∀ a m, W a m = (ends m).filter (fun w => ∃ e, ok e ∧ ends e = {a, w}) := ⟨_, fun _ _ => rfl⟩
  have Wsub (a : V) (m : E) : W a m ⊆ ends m := by rw [hW]; exact filter_subset _ _
  -- (2) per gematchte kant samen hoogstens twee buren, anders augmentatie u–z′, v–z
  have pairBound (m : E) (hm : m ∈ M) : (W u m).card + (W v m).card ≤ 2 := by
    have aug : ∀ a b : V, a ∉ M.biUnion ends → b ∉ M.biUnion ends → a ≠ b →
        W a m = ends m → (W b m).Nonempty → False := by
      intro a b ha hb ab hfull hne
      obtain ⟨z, hz⟩ := hne
      rw [hW] at hz
      obtain ⟨hzm, eb, hokb, heb⟩ := mem_filter.mp hz
      obtain ⟨z', hz'm, zz⟩ :=
        exists_mem_ne (by rw [two m]; norm_num : 1 < (ends m).card) z
      have hz'W : z' ∈ W a m := by rw [hfull]; exact hz'm
      rw [hW] at hz'W
      obtain ⟨-, ea, hoka, hea⟩ := mem_filter.mp hz'W
      have mCov (f : E) (hf : f ∈ M.erase m) (x : V) (hx : x ∈ ends f) (hxm : x ∈ ends m) :
          False := by
        obtain ⟨fm, hfM⟩ := mem_erase.mp hf
        exact disjoint_left.mp (hM.2 f hfM m hm fm) hx hxm
      have inCv (f : E) (hf : f ∈ M.erase m) (x : V) (hx : x ∈ ends f) : x ∈ M.biUnion ends :=
        subset_biUnion_of_mem ends (mem_erase.mp hf).2 hx
      have hErase : IsMatch ends ok (M.erase m) :=
        ⟨fun f hf => hM.1 f (mem_erase.mp hf).2,
         fun f hf g hg fg => hM.2 f (mem_erase.mp hf).2 g (mem_erase.mp hg).2 fg⟩
      have zcv : z ∈ M.biUnion ends := subset_biUnion_of_mem ends hm hzm
      have z'cv : z' ∈ M.biUnion ends := subset_biUnion_of_mem ends hm hz'm
      have dis1 : Disjoint (ends eb) ((M.erase m).biUnion ends) := by
        rw [heb]
        apply disjoint_left.mpr
        intro x hx hxc
        obtain ⟨f, hf, hxf⟩ := mem_biUnion.mp hxc
        rcases mem_insert.mp hx with rfl | hx
        · exact hb (inCv f hf _ hxf)
        · rw [mem_singleton.mp hx] at hxf; exact mCov f hf z hxf hzm
      obtain ⟨n1, M1⟩ := extend hErase hokb (endsNe eb) dis1
      have dis2 : Disjoint (ends ea) ((insert eb (M.erase m)).biUnion ends) := by
        rw [hea, biUnion_insert, heb]
        apply disjoint_left.mpr
        intro x hx hxc
        rcases mem_union.mp hxc with hxb | hxc
        · simp only [mem_insert, mem_singleton] at hx hxb
          rcases hx with rfl | rfl <;> rcases hxb with h | h
          · exact ab h
          · exact ha (by rw [h]; exact zcv)
          · exact hb (by rw [← h]; exact z'cv)
          · exact zz h
        · obtain ⟨f, hf, hxf⟩ := mem_biUnion.mp hxc
          rcases mem_insert.mp hx with rfl | hx
          · exact ha (inCv f hf _ hxf)
          · rw [mem_singleton.mp hx] at hxf; exact mCov f hf z' hxf hz'm
      obtain ⟨n2, M2⟩ := extend M1 hoka (endsNe ea) dis2
      have hc := big _ M2
      rw [card_insert_of_notMem n2, card_insert_of_notMem n1, card_erase_of_mem hm] at hc
      have : 0 < M.card := card_pos.mpr ⟨m, hm⟩
      omega
    have cu : (W u m).card ≤ 2 := (card_le_card (Wsub u m)).trans (two m).le
    have cv2 : (W v m).card ≤ 2 := (card_le_card (Wsub v m)).trans (two m).le
    by_contra hlt
    rcases (by omega : ((W u m).card = 2 ∧ 1 ≤ (W v m).card) ∨
        ((W v m).card = 2 ∧ 1 ≤ (W u m).card)) with ⟨h2, h1⟩ | ⟨h2, h1⟩
    · exact aug u v hu' hv' uv
        (eq_of_subset_of_card_le (Wsub u m) (by rw [h2, two m])) (card_pos.mp h1)
    · exact aug v u hv' hu' uv.symm
        (eq_of_subset_of_card_le (Wsub v m) (by rw [h2, two m])) (card_pos.mp h1)
  -- (3) toegestane kanten aan een ongedekt punt raken een gematchte kant
  have edgeBound (a : V) (ha : a ∉ M.biUnion ends) (m : E) (hm : m ∈ M) :
      ((univ.filter (fun e => ok e ∧ a ∈ ends e)).filter
        (fun e => ¬ Disjoint (ends e) (ends m))).card ≤ (W a m).card := by
    calc _ = (((univ.filter (fun e => ok e ∧ a ∈ ends e)).filter
            (fun e => ¬ Disjoint (ends e) (ends m))).image ends).card :=
          (card_image_of_injective _ inj).symm
      _ ≤ ((W a m).image (fun w => ({a, w} : Finset V))).card := by
          apply card_le_card
          intro s hs
          obtain ⟨e, he, rfl⟩ := mem_image.mp hs
          obtain ⟨he1, hdis⟩ := mem_filter.mp he
          obtain ⟨-, hok, hae⟩ := mem_filter.mp he1
          obtain ⟨w, hwe, hwm⟩ := not_disjoint_iff.mp hdis
          have wa : w ≠ a := fun h => ha (by rw [← h]; exact subset_biUnion_of_mem ends hm hwm)
          have pe := pairOf e hae hwe wa.symm
          refine mem_image.mpr ⟨w, ?_, pe.symm⟩
          rw [hW]
          exact mem_filter.mpr ⟨hwm, e, hok, pe⟩
      _ ≤ (W a m).card := card_image_le
  have Ebound (a : V) (ha : a ∉ M.biUnion ends) :
      (univ.filter (fun e => ok e ∧ a ∈ ends e)).card ≤ ∑ m ∈ M, (W a m).card := by
    calc _ ≤ (M.biUnion (fun m => (univ.filter (fun e => ok e ∧ a ∈ ends e)).filter
            (fun e => ¬ Disjoint (ends e) (ends m)))).card := by
          apply card_le_card
          intro e he
          obtain ⟨-, hok, hae⟩ := mem_filter.mp he
          obtain ⟨w, hw, wa⟩ :=
            exists_mem_ne (by rw [two e]; norm_num : 1 < (ends e).card) a
          obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp (otherCov a ha e hok hae w hw wa)
          exact mem_biUnion.mpr ⟨m, hm, mem_filter.mpr ⟨he, not_disjoint_iff.mpr ⟨w, hw, hwm⟩⟩⟩
      _ ≤ ∑ m ∈ M, ((univ.filter (fun e => ok e ∧ a ∈ ends e)).filter
            (fun e => ¬ Disjoint (ends e) (ends m))).card := card_biUnion_le
      _ ≤ ∑ m ∈ M, (W a m).card := sum_le_sum fun m hm => edgeBound a ha m hm
  have su := Ebound u hu'
  have sv := Ebound v hv'
  have tot : ∑ m ∈ M, (W u m).card + ∑ m ∈ M, (W v m).card ≤ 2 * M.card := by
    rw [← sum_add_distrib]
    calc _ ≤ ∑ _m ∈ M, 2 := sum_le_sum fun m hm => pairBound m hm
      _ = 2 * M.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have du := deg u
  have dv := deg v
  omega

/-- **Maskervorm.** Liggen op elk punt hoogstens 3 gedragen paren, dan bestaat er een vrije
factor uit 4 paarsgewijs disjuncte paren buiten `A` (`EFLMask.mask M` als masker). -/
theorem free_factor (A : Finset (Fin 28))
    (load : ∀ x : Fin 8, (A.filter (fun i => x ∈ EFLK8LineCount.ends i)).card ≤ 3) :
    ∃ M : Finset (Fin 28), M.card = 4 ∧ (∀ i ∈ M, i ∉ A) ∧
      (∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (EFLK8LineCount.ends i) (EFLK8LineCount.ends j)) := by
  classical
  have inj : Function.Injective EFLK8LineCount.ends := by decide +kernel
  have two : ∀ i, (EFLK8LineCount.ends i).card = 2 := by decide +kernel
  have seven : ∀ x : Fin 8,
      (univ.filter (fun i : Fin 28 => x ∈ EFLK8LineCount.ends i)).card = 7 := by decide +kernel
  obtain ⟨M, h4, hM, -⟩ := perfect_avoiding EFLK8LineCount.ends inj two (by simp)
    (fun i => i ∉ A) (by
      intro x
      have sub : univ.filter (fun i : Fin 28 => x ∈ EFLK8LineCount.ends i) ⊆
          univ.filter (fun i => i ∉ A ∧ x ∈ EFLK8LineCount.ends i) ∪
            A.filter (fun i => x ∈ EFLK8LineCount.ends i) := by
        intro i hi
        have hx := (mem_filter.mp hi).2
        by_cases hA : i ∈ A
        · exact mem_union_right _ (mem_filter.mpr ⟨hA, hx⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hA, hx⟩)
      have h := (card_le_card sub).trans (card_union_le _ _)
      rw [seven x] at h
      let free := (univ.filter (fun i : Fin 28 => i ∉ A ∧ x ∈ EFLK8LineCount.ends i)).card
      let used := (A.filter (fun i => x ∈ EFLK8LineCount.ends i)).card
      have total : 7 ≤ free + used := h
      have upper : used ≤ 3 := load x
      change 4 ≤ free
      omega)
  exact ⟨M, h4, hM.1, hM.2⟩

end EFLFreeFactor

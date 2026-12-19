module
public import EFL13.Rank5Local.DegenW
public import EFL13.BKWResult
@[expose] public section

/-!
# De Z_lo-tak van A4: elke niet-rest-instantie is kleurbaar (Claude, privé)

Invoer: alleen de meetkunde (Space, |L| = 5, korte lijnen, |H67| ≤ 1, M0 een matching van buitenlijnen) en ¬A5.
Geen voorwaarde op Pr: Pr = Pr_w ∪ Pr_lo met Pr_w = randen naar Z_hi en Pr_lo = randen naar Z_lo.

1. Kleur Hp ∪ W(Pr_w) gretig met 12 kleuren ≠ 0 en kleur 0 vast op L en M0 (`EFLDegenW.degen_w`).
2. Kleur Pr_lo met `BKW.list_edge_colouring`. De lijst van e = (b, z) mijdt de Hp-kleuren van b en z en de kleur
   van de w-rand van b: |Λ(e)| ≥ 13 − (1 + r b) − d z − hw b ≥ 7 − r b − hw b, want z ∈ Z_lo heeft d z = 5.
   De graden zijn p_lo(b) en ≤ q(z); het tweede disjunct van ¬A5 is precies max(p_lo, q) ≤ 7 − r − hw.
3. `assemble5` met kleur 0 als overlap; (R) en (L) uit het eerste disjunct van ¬A5.
-/

open Finset LL EFL13Rank5 EFLA5 EFLDegen EFLDegenW

namespace EFLZlo

variable {F : Finset Line} {L : Line} {M0 : Finset Line}

theorem zhi_sub : Zhi F L ⊆ H67 F L := by
  intro x hx
  unfold Zhi at hx
  split_ifs at hx with h
  · exact hx
  · exact absurd hx (notMem_empty _)

/-- Punten van Z_lo: buiten L, niet in Z_hi, graad 5. -/
theorem zlo_props {x : P} (hx : x ∈ Zlo F L M0) : x ∉ L ∧ x ∉ Zhi F L ∧ d F L x = 5 := by
  unfold Zlo at hx
  split_ifs at hx with hu
  · obtain ⟨hT, -⟩ := mem_sdiff.1 hx
    unfold T at hT
    simp only [hu, ↓reduceIte] at hT
    obtain ⟨h1, h2, h3, -⟩ := mem_filter.1 hT
    exact ⟨(mem_sdiff.1 h1).2, h2, h3⟩
  · exact absurd hx (notMem_empty _)

theorem zlo_not_h67 {x : P} (hx : x ∈ Zlo F L M0) : x ∉ H67 F L := by
  intro h
  have := (mem_filter.1 h).2
  have := (zlo_props hx).2.2
  omega

theorem pr_cases {e : P × P} (he : e ∈ PrRule F L M0) :
    e.2 ∈ Zhi F L ∨ (e.2 ∈ Zlo F L M0 ∧ r F L e.1 ≤ 2) :=
  (mem_filter.1 he).2

/-- **De Z_lo-tak (en daarmee alle niet-rest-instanties).** -/
theorem a4_zlo (g : Space F) (hL : L ∈ F) (h5 : L.card = 5)
    (hshort : ∀ M ∈ F, M ≠ L → M.card ≤ 4) (hH : (H67 F L).card ≤ 1)
    (hM0F : M0 ⊆ Out F L) (hM0 : ∀ M ∈ M0, ∀ N ∈ M0, M ≠ N → Disjoint M N)
    (hrest : ¬ A5 F L M0) :
    EFL13Completion.Colorable F := by
  classical
  set Pr := PrRule F L M0 with hPrdef
  set Prw := Pr.filter (fun e => e.2 ∈ Zhi F L) with hPrw
  set Prlo := Pr.filter (fun e => e.2 ∈ Zlo F L M0) with hPrlo
  have hE : Pr ⊆ E F L := filter_subset _ _
  have hEw : Prw ⊆ E F L := (filter_subset _ _).trans hE
  have hww : ∀ e ∈ Prw, e.2 ∈ H67 F L := fun e he => zhi_sub (mem_filter.1 he).2
  have hM0L : ∀ M ∈ M0, Disjoint M L := fun M hM => (mem_filter.1 (hM0F hM)).2
  have hLHp : L ∈ Hp F L := mem_filter.2 ⟨hL, Or.inl rfl⟩
  have hM0Hp : ∀ M ∈ M0, M ∈ Hp F L := by
    intro M hM
    have hMF := (mem_filter.1 (hM0F hM)).1
    refine mem_filter.2 ⟨hMF, Or.inr ?_⟩
    rw [sdiff_eq_self_of_disjoint (hM0L M hM)]
    exact g.size M hMF
  have hpal : (univ.erase (0 : Fin 13)).card = 12 := by decide
  -- stap 1: Hp ∪ W(Pr_w) gretig
  obtain ⟨c, cfix, -, cprop⟩ := greedy_deg (Hp F L ∪ Wl Prw) (insert L M0) (fun _ => 0) (univ.erase 0)
    (fun _ => ∅)
    (by
      intro S hS hne
      have hS' : S ⊆ (Hp F L ∪ Wl Prw).erase L := by
        intro N hN
        obtain ⟨h1, h2⟩ := mem_sdiff.1 (hS hN)
        exact mem_erase.2 ⟨fun e => h2 (e ▸ mem_insert_self _ _), h1⟩
      obtain ⟨M, hM, hlt⟩ := degen_w g hL h5 hshort hH hEw hww S hS' hne
      refine ⟨M, hM, ?_⟩
      have h0 : (univ.erase (0 : Fin 13)) ∩
          (((Hp F L ∪ Wl Prw).filter (fun N => N ∈ insert L M0 ∧ Conf M N)).image (fun _ => (0 : Fin 13)) ∪
            ∅) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro k hk
        obtain ⟨hk1, hk2⟩ := mem_inter.1 hk
        rcases mem_union.1 hk2 with h | h
        · obtain ⟨_, _, rfl⟩ := mem_image.1 h
          exact (mem_erase.1 hk1).1 rfl
        · exact notMem_empty _ h
      rw [h0, card_empty, hpal]
      omega)
    (by
      intro M _ N _ hM hN hC
      exfalso
      obtain ⟨hne, hnd⟩ := hC
      rcases mem_insert.1 hM with rfl | hM' <;> rcases mem_insert.1 hN with rfl | hN'
      · exact hne rfl
      · exact hnd (hM0L N hN').symm
      · exact hnd (hM0L M hM')
      · exact hnd (hM0 M hM' N hN' hne))
  have cL : c L = 0 := cfix L (mem_insert_self _ _)
  have cM : ∀ M ∈ M0, c M = 0 := fun M hM => cfix M (mem_insert_of_mem hM)
  have hWl : ∀ e ∈ Prw, ({e.1, e.2} : Line) ∈ Hp F L ∪ Wl Prw := fun e he =>
    mem_union_right _ (mem_image.2 ⟨e, he, rfl⟩)
  -- stap 2: Pr_lo met BKW
  set wc : P → Finset (Fin 13) := fun b => (Prw.filter (fun f => f.1 = b)).image (fun f => c ({f.1, f.2} : Line))
    with hwc
  set Λ : P × P → Finset (Fin 13) := fun e => univ \ (cols F L c e.1 ∪ cols F L c e.2 ∪ wc e.1) with hΛ
  have hnot := not_or.1 hrest
  have hbig : ∀ e ∈ Prlo, max (BKW.degL Prlo e.1) (BKW.degR Prlo e.2) ≤ (Λ e).card := by
    intro e he
    obtain ⟨hePr, hez⟩ := mem_filter.1 he
    obtain ⟨hbL, hzL, -⟩ := mem_E.1 (hE hePr)
    have hd5 := (zlo_props hez).2.2
    -- lijstgrootte
    have hU : (cols F L c e.1 ∪ cols F L c e.2 ∪ wc e.1).card ≤ (r F L e.1 + 1) + d F L e.2 + hw F L M0 e.1 := by
      refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
        (add_le_add (cols_left c hbL) (cols_right c hzL))) ?_)
      refine card_image_le.trans ?_
      unfold hw
      split_ifs with hex
      · rw [card_le_one]
        intro f hf f' hf'
        obtain ⟨hfw, hf1⟩ := mem_filter.1 hf
        obtain ⟨hf'w, hf'1⟩ := mem_filter.1 hf'
        have h2 : f.2 = f'.2 := card_le_one.1 hH _ (hww f hfw) _ (hww f' hf'w)
        exact Prod.ext (hf1.trans hf'1.symm) h2
      · rw [Nat.le_zero, card_eq_zero]
        apply eq_empty_of_forall_notMem
        intro f hf
        obtain ⟨hfw, hf1⟩ := mem_filter.1 hf
        exact hex ⟨f.2, (mem_filter.1 hfw).2, hf1 ▸ (mem_filter.1 hfw).1⟩
    have hΛc : (Λ e).card = 13 - (cols F L c e.1 ∪ cols F L c e.2 ∪ wc e.1).card := by
      simp only [hΛ]
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    -- graden
    have hdL : BKW.degL Prlo e.1 ≤ plo F L M0 e.1 := by
      unfold BKW.degL plo
      apply card_le_card
      intro f hf
      obtain ⟨hf1, hf2⟩ := mem_filter.1 hf
      obtain ⟨hf3, hf4⟩ := mem_filter.1 hf1
      exact mem_filter.2 ⟨hf3, hf2, hf4⟩
    have hdR : BKW.degR Prlo e.2 ≤ qx Pr e.2 := by
      unfold BKW.degR qx
      apply card_le_card
      intro f hf
      obtain ⟨hf1, hf2⟩ := mem_filter.1 hf
      exact mem_filter.2 ⟨(mem_filter.1 hf1).1, hf2⟩
    have hA : ¬ (7 < r F L e.1 + hw F L M0 e.1 + max (plo F L M0 e.1) (qx Pr e.2)) :=
      fun h => hnot.2 ⟨e, hePr, hez, h⟩
    have hrb := (pr_cases hePr).resolve_left (zlo_props hez).2.1
    rw [hΛc]
    have := le_max_left (plo F L M0 e.1) (qx Pr e.2)
    have := le_max_right (plo F L M0 e.1) (qx Pr e.2)
    apply max_le <;> omega
  obtain ⟨cb, cbL, cbp⟩ := BKW.list_edge_colouring Prlo Λ hbig
  -- stap 3: samenvoegen
  set cp : P × P → Fin 13 := fun e => if e.2 ∈ Zhi F L then c ({e.1, e.2} : Line) else cb e with hcp
  have hlo : ∀ e ∈ Pr, e.2 ∉ Zhi F L → e ∈ Prlo := fun e he hz =>
    mem_filter.2 ⟨he, ((pr_cases he).resolve_left hz).1⟩
  have hwin : ∀ e ∈ Pr, e.2 ∈ Zhi F L → e ∈ Prw := fun e he hz => mem_filter.2 ⟨he, hz⟩
  have cpw : ∀ e, e.2 ∈ Zhi F L → cp e = c ({e.1, e.2} : Line) := fun e h => by simp only [hcp, h, ↓reduceIte]
  have cplo : ∀ e, e.2 ∉ Zhi F L → cp e = cb e := fun e h => by simp only [hcp, h, ↓reduceIte]
  have inΛ : ∀ e ∈ Pr, e.2 ∉ Zhi F L → ∀ k ∈ cols F L c e.1 ∪ cols F L c e.2 ∪ wc e.1, cp e ≠ k := by
    intro e he hz k hk heq
    have := cbL e (hlo e he hz)
    rw [← cplo e hz, heq] at this
    exact (mem_sdiff.1 this).2 hk
  -- kleur 0 ligt op elk anker (via L) en op elk punt van cov M0
  have ov : ∀ e ∈ E F L, xc M0 e.2 ≤ (colsP F L c Pr cp e.1 ∩ colsP F L c Pr cp e.2).card := by
    intro e he
    unfold xc
    split_ifs with hx
    · obtain ⟨M, hM, hxM⟩ := mem_biUnion.1 hx
      have h0 : (0 : Fin 13) ∈ colsP F L c Pr cp e.1 ∩ colsP F L c Pr cp e.2 := by
        refine mem_inter.2 ⟨?_, ?_⟩
        · exact mem_union_left _ (mem_image.2 ⟨L, mem_thru.2 ⟨hLHp, (mem_E.1 he).1⟩, cL⟩)
        · exact mem_union_left _ (mem_image.2 ⟨M, mem_thru.2 ⟨hM0Hp M hM, hxM⟩, cM M hM⟩)
      exact card_pos.2 ⟨0, h0⟩
    · exact Nat.zero_le _
  have h1 : ∀ e ∈ E F L \ Pr, ¬ (7 + xc M0 e.2 < r F L e.1 + pa Pr e.1 + o F L e.2 ∨
      4 + r F L e.1 + ex F L e.1 + xc M0 e.2 < d F L e.2 + qx Pr e.2) := fun e he h => hnot.1 ⟨e, he, h⟩
  -- de lijn van een w-rand is geen Hp-lijn en twee w-randen met een gemeenschappelijk punt hebben snijdende lijnen
  have wline_ne : ∀ e ∈ Prw, ∀ M ∈ Hp F L, M ≠ ({e.1, e.2} : Line) := fun e he M hM heq =>
    wl_not_hp hEw hww (mem_image.2 ⟨e, he, rfl⟩) (heq ▸ hM)
  refine assemble5 g hL h5 c Pr hE cp
    (fun M hM N hN hne hnd => cprop M (mem_union_left _ hM) N (mem_union_left _ hN) ⟨hne, hnd⟩) ?_ ?_ ?_ ?_
  · -- properP
    intro e he f hf hef hsh
    obtain ⟨ea, ex', -⟩ := mem_E.1 (hE he)
    obtain ⟨fa, fx, -⟩ := mem_E.1 (hE hf)
    by_cases hez : e.2 ∈ Zhi F L <;> by_cases hfz : f.2 ∈ Zhi F L
    · rw [cpw e hez, cpw f hfz]
      refine cprop _ (hWl e (hwin e he hez)) _ (hWl f (hwin f hf hfz)) ⟨?_, ?_⟩
      · intro heq
        apply hef
        have h1 : e.1 ∈ ({f.1, f.2} : Line) := heq ▸ (by simp)
        have h2 : e.2 ∈ ({f.1, f.2} : Line) := heq ▸ (by simp)
        have k1 : e.1 = f.1 := by
          rcases mem_insert.1 h1 with h | h
          · exact h
          · exact absurd ((mem_singleton.1 h) ▸ ea) fx
        have k2 : e.2 = f.2 := by
          rcases mem_insert.1 h2 with h | h
          · exact absurd (h ▸ fa) ex'
          · exact mem_singleton.1 h
        exact Prod.ext k1 k2
      · rcases hsh with h | h
        · exact not_disjoint_iff.2 ⟨e.1, by simp, by rw [h]; simp⟩
        · exact not_disjoint_iff.2 ⟨e.2, by simp, by rw [h]; simp⟩
    · -- e een w-rand, f een Z_lo-rand: alleen e.1 = f.1 mogelijk
      have h1 : e.1 = f.1 := by
        rcases hsh with h | h
        · exact h
        · exact absurd (h ▸ hez) hfz
      intro heq
      apply inΛ f hf hfz (cp e) (mem_union_right _ ?_) heq.symm
      rw [cpw e hez]
      exact mem_image.2 ⟨e, mem_filter.2 ⟨hwin e he hez, h1⟩, rfl⟩
    · have h1 : e.1 = f.1 := by
        rcases hsh with h | h
        · exact h
        · exact absurd (h ▸ hfz) hez
      intro heq
      apply inΛ e he hez (cp f) (mem_union_right _ ?_) heq
      rw [cpw f hfz]
      exact mem_image.2 ⟨f, mem_filter.2 ⟨hwin f hf hfz, h1.symm⟩, rfl⟩
    · rw [cplo e hez, cplo f hfz]
      exact cbp e (hlo e he hez) f (hlo f hf hfz) hef hsh
  · -- mixed
    intro e he M hM hmem
    by_cases hez : e.2 ∈ Zhi F L
    · rw [cpw e hez]
      refine cprop M (mem_union_left _ hM) _ (hWl e (hwin e he hez)) ⟨wline_ne e (hwin e he hez) M hM, ?_⟩
      rcases hmem with h | h
      · exact not_disjoint_iff.2 ⟨e.1, h, by simp⟩
      · exact not_disjoint_iff.2 ⟨e.2, h, by simp⟩
    · intro heq
      apply inΛ e he hez (c M) _ heq.symm
      rcases hmem with h | h
      · exact mem_union_left _ (mem_union_left _ (mem_image.2 ⟨M, mem_thru.2 ⟨hM, h⟩, rfl⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨M, mem_thru.2 ⟨hM, h⟩, rfl⟩))
  · intro e he
    have := h1 e he
    have := ov e (mem_sdiff.1 he).1
    simp only [not_or, not_lt] at *
    omega
  · intro e he
    have := h1 e he
    have := ov e (mem_sdiff.1 he).1
    simp only [not_or, not_lt] at *
    omega

/-- **Dezelfde stelling met de DeelI-invoer.** -/
theorem a4_zlo_deelI (h : DeelI F L M0) (hrest : ¬ A5 F L M0) : EFL13Completion.Colorable F := by
  obtain ⟨g, hL, h5, hshort, -, hH, ⟨hM0F, hM0, -⟩, -⟩ := h
  exact a4_zlo g hL h5 hshort hH hM0F hM0 hrest

end EFLZlo

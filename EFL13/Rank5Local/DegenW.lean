module
public import EFL13.Rank5Local.Degen
@[expose] public section

/-!
# De w-tak van A4: Pr bestaat alleen uit w-randen (Claude, privé)

Idee: een w-rand (a, w) ∈ Pr is de 2-lijn {a, w} ∈ F. Kleur Hp ∪ W (W = de lijnen van Pr) in één gretige ronde
met 12 kleuren ≠ 0, met kleur 0 vast op L en M0. Dan geeft de kleuring zelf `proper`, `properP` en `mixed` van
`assemble5`; Hall (Lemma 1.4) is niet nodig.

Degeneratie van Hp ∪ W met dezelfde fasen als `EFLDegen.fase`:
* fase 2 (lijn door w, ook de w-randen): alle buren gaan door w, en door w gaan ≤ 12 lijnen: ≤ 11;
* fase 1: een buur door een anker die w raakt is de enige lijn door a en w: weer ≤ 2 per anker;
* fase 0: een w-rand door het anker a dwingt r(a) ≤ 3: weer ≤ 3 per anker.
-/

open Finset LL EFL13Rank5 EFLA5 EFLDegen

namespace EFLDegenW

variable {F : Finset Line} {L : Line}

/-- De lijnen van de voorgekleurde randen. -/
def Wl (Pr : Finset (P × P)) : Finset Line := Pr.image (fun e => ({e.1, e.2} : Line))

theorem thru_le_twelve (g : Space F) (w : P) : (thru F w).card ≤ 12 := by
  classical
  have hpd : ((thru F w : Set Line)).PairwiseDisjoint (fun N => N.erase w) := by
    intro N hN N' hN' hne
    rw [Function.onFun, disjoint_left]
    intro z hz hz'
    exact hne (g.eq (mem_thru.1 hN).1 (mem_thru.1 hN').1 (Ne.symm (mem_erase.1 hz).1) (mem_thru.1 hN).2
      (mem_erase.1 hz).2 (mem_thru.1 hN').2 (mem_erase.1 hz').2)
  have hsum : ∑ N ∈ thru F w, (N.erase w).card ≤ 12 := by
    rw [← card_biUnion hpd]
    have : ((thru F w).biUnion (fun N => N.erase w)) ⊆ univ.erase w := by
      intro z hz
      obtain ⟨N, -, hz⟩ := mem_biUnion.1 hz
      exact mem_erase.2 ⟨(mem_erase.1 hz).1, mem_univ _⟩
    exact le_trans (card_le_card this) (by rw [card_erase_of_mem (mem_univ _)]; rfl)
  have h1 : ∑ N ∈ thru F w, 1 ≤ ∑ N ∈ thru F w, (N.erase w).card := by
    refine sum_le_sum (fun N hN => ?_)
    have := g.size N (mem_thru.1 hN).1
    rw [card_erase_of_mem (mem_thru.1 hN).2]
    omega
  have h2 : ∑ N ∈ thru F w, 1 = (thru F w).card * 1 := sum_const_nat (fun _ _ => rfl)
  omega

section
variable {Pr : Finset (P × P)}

theorem wl_cases (hE : Pr ⊆ E F L) (hw : ∀ e ∈ Pr, e.2 ∈ H67 F L) {N : Line} (hN : N ∈ Wl Pr) :
    ∃ e ∈ Pr, N = {e.1, e.2} ∧ e.1 ∈ L ∧ e.2 ∉ L ∧ e.2 ∈ H67 F L ∧ N ∈ F := by
  obtain ⟨e, he, rfl⟩ := mem_image.1 hN
  obtain ⟨h1, h2, h3⟩ := mem_E.1 (hE he)
  exact ⟨e, he, rfl, h1, h2, hw e he, h3⟩

theorem wl_sdiff (hE : Pr ⊆ E F L) (hw : ∀ e ∈ Pr, e.2 ∈ H67 F L) {N : Line} (hN : N ∈ Wl Pr) :
    (N \ L).card ≤ 1 := by
  obtain ⟨e, -, rfl, h1, -, -, -⟩ := wl_cases hE hw hN
  refine le_trans (card_le_card (s := ({e.1, e.2} : Line) \ L) (t := {e.2}) ?_) (by simp)
  intro z hz
  obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
  rcases mem_insert.1 hz1 with rfl | h
  · exact absurd h1 hz2
  · exact h

theorem wl_meets (hE : Pr ⊆ E F L) (hw : ∀ e ∈ Pr, e.2 ∈ H67 F L) {N : Line} (hN : N ∈ Wl Pr) :
    ¬ Disjoint N (H67 F L) := by
  obtain ⟨e, -, rfl, -, -, hH, -⟩ := wl_cases hE hw hN
  exact not_disjoint_iff.2 ⟨e.2, by simp, hH⟩

theorem wl_not_hp (hE : Pr ⊆ E F L) (hw : ∀ e ∈ Pr, e.2 ∈ H67 F L) {N : Line} (hN : N ∈ Wl Pr) :
    N ∉ Hp F L := by
  intro h
  obtain ⟨e, -, rfl, h1, h2, -, -⟩ := wl_cases hE hw hN
  rcases (mem_filter.1 h).2 with h' | h'
  · have h2L : e.2 ∈ L := by rw [← h']; simp
    exact h2 h2L
  · have := wl_sdiff hE hw hN
    omega

/-- **Degeneratie van Hp ∪ W.** -/
theorem degen_w (g : Space F) (hL : L ∈ F) (h5 : L.card = 5)
    (hshort : ∀ M ∈ F, M ≠ L → M.card ≤ 4) (hH : (H67 F L).card ≤ 1)
    (hE : Pr ⊆ E F L) (hw : ∀ e ∈ Pr, e.2 ∈ H67 F L) :
    ∀ S ⊆ (Hp F L ∪ Wl Pr).erase L, S.Nonempty → ∃ M ∈ S, (S.filter (Conf M)).card < 12 := by
  intro S hS hne
  obtain ⟨M, hM, hmin⟩ := exists_min_image S (fase F L) hne
  refine ⟨M, hM, ?_⟩
  have hHL : ∀ w ∈ H67 F L, w ∉ L := fun w hw => (mem_sdiff.1 (mem_filter.1 hw).1).2
  have hSF : ∀ N ∈ S, N ≠ L ∧ (N ∈ Hp F L ∨ N ∈ Wl Pr) := fun N hN =>
    ⟨(mem_erase.1 (hS hN)).1, mem_union.1 (mem_erase.1 (hS hN)).2⟩
  have hinF : ∀ N ∈ S, N ∈ F := by
    intro N hN
    rcases (hSF N hN).2 with h | h
    · exact (mem_filter.1 h).1
    · obtain ⟨_, _, _, _, _, _, hF⟩ := wl_cases hE hw h
      exact hF
  obtain ⟨hML, hMcase⟩ := hSF M hM
  have hMF := hinF M hM
  by_cases h2 : ¬ Disjoint M (H67 F L)
  · -- fase 2: alle lijnen van S gaan door w; door w gaan ≤ 12 lijnen
    obtain ⟨w, hwM, hwH⟩ := not_disjoint_iff.1 h2
    have hall : ∀ N ∈ S, w ∈ N := by
      intro N hN
      have hle := hmin N hN
      rw [fase_two h2] at hle
      have hN2 : ¬ Disjoint N (H67 F L) := by
        intro hd
        by_cases h3 : 3 ≤ (N \ L).card
        · rw [fase_one hd h3] at hle; omega
        · rw [fase_zero hd h3] at hle; omega
      obtain ⟨w', hw'N, hw'H⟩ := not_disjoint_iff.1 hN2
      rwa [card_le_one.1 hH w hwH w' hw'H]
    have hsub : S.filter (Conf M) ⊆ (thru F w).erase M := by
      intro N hN
      obtain ⟨hNS, hC⟩ := mem_filter.1 hN
      exact mem_erase.2 ⟨fun e => hC.1 e.symm, mem_thru.2 ⟨hinF N hNS, hall N hNS⟩⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem (mem_thru.2 ⟨hMF, hwM⟩)] at hc
    have := thru_le_twelve g w
    omega
  · have hMH : Disjoint M (H67 F L) := not_not.1 h2
    have hMHp : M ∈ Hp F L := by
      rcases hMcase with h | h
      · exact h
      · exact absurd (wl_meets hE hw h) h2
    have hM2 : 2 ≤ (M \ L).card := by
      rcases (mem_filter.1 hMHp).2 with h | h
      · exact absurd h hML
      · exact h
    have hMc : M.card ≤ 4 := hshort M hMF hML
    have hsplit : (M \ L).card + (M ∩ L).card = M.card := card_sdiff_add_card_inter M L
    have hj : (M ∩ L).card ≤ 1 := meet_le g hL hMF hML
    have hyH : ∀ y ∈ M \ L, y ∉ H67 F L := fun y hy => disjoint_left.1 hMH (mem_sdiff.1 hy).1
    have hMa : ∀ a ∈ M ∩ L, M ∈ thru (Anc F L) a := fun a ha =>
      hp_anchor_sub (mem_inter.1 ha).2 (mem_erase.2 ⟨hML, mem_thru.2 ⟨hMHp, (mem_inter.1 ha).1⟩⟩)
    have hMy : ∀ y ∈ M \ L, M ∈ thru (Hp F L) y := fun y hy => mem_thru.2 ⟨hMHp, (mem_sdiff.1 hy).1⟩
    -- een buur door een buitenpunt y ∉ H67 ligt in Hp
    have hyHp : ∀ y ∈ M \ L, ∀ N ∈ S, y ∈ N → N ∈ Hp F L := by
      intro y hy N hN hyN
      rcases (hSF N hN).2 with h | h
      · exact h
      · exfalso
        obtain ⟨e, -, rfl, h1, -, hH', -⟩ := wl_cases hE hw h
        rcases mem_insert.1 hyN with rfl | h'
        · exact (mem_sdiff.1 hy).2 h1
        · rw [mem_singleton.1 h'] at hy
          exact hyH _ hy hH'
    -- een buur door een anker: verankerd of een w-rand
    have hanc : ∀ a ∈ M ∩ L, ∀ N ∈ S, a ∈ N → N ∈ Hp F L → N ∈ thru (Anc F L) a := by
      intro a ha N hN haN hNHp
      exact hp_anchor_sub (mem_inter.1 ha).2 (mem_erase.2 ⟨(hSF N hN).1, mem_thru.2 ⟨hNHp, haN⟩⟩)
    have hmeet1 : ∀ a ∈ M ∩ L, ((thru F a).filter (fun N => ¬ Disjoint N (H67 F L))).card ≤ 1 := by
      intro a ha
      exact le_one_meets g hH (fun h => hHL a h (mem_inter.1 ha).2) (thru F a)
        (fun N hN => (mem_thru.1 hN).1) (fun N hN => (mem_thru.1 hN).2)
    by_cases h1 : 3 ≤ (M \ L).card
    · -- fase 1
      have hlongN : ∀ N ∈ S, 3 ≤ (N \ L).card ∨ ¬ Disjoint N (H67 F L) := by
        intro N hN
        have hle := hmin N hN
        rw [fase_one hMH h1] at hle
        by_cases hd : Disjoint N (H67 F L)
        · by_cases h3 : 3 ≤ (N \ L).card
          · exact Or.inl h3
          · rw [fase_zero hd h3] at hle; omega
        · exact Or.inr hd
      have hy : ∀ y ∈ M \ L, (Nb S M y).card ≤ (9 - (M \ L).card) / 2 := by
        intro y hy
        have hsub : Nb S M y ⊆ (thru (Hp F L) y).filter
            (fun N => N ≠ M ∧ (3 ≤ (N \ L).card ∨ ¬ Disjoint N (H67 F L))) := by
          intro N hN
          obtain ⟨hNS, hNM, hyN⟩ := mem_filter.1 hN
          exact mem_filter.2 ⟨mem_thru.2 ⟨hyHp y hy N hNS hyN, hyN⟩, hNM, hlongN N hNS⟩
        have := long_count g h5 hH (mem_sdiff.1 hy).2 (hyH y hy) (hMy y hy)
        have := card_le_card hsub
        omega
      have ha : ∀ a ∈ M ∩ L, (Nb S M a).card ≤ 2 := by
        intro a ha
        have haL := (mem_inter.1 ha).2
        have hsub : Nb S M a ⊆ (thru (Anc F L) a).filter (fun N => N ≠ M ∧ 3 ≤ (N \ L).card) ∪
            (thru F a).filter (fun N => ¬ Disjoint N (H67 F L)) := by
          intro N hN
          obtain ⟨hNS, hNM, haN⟩ := mem_filter.1 hN
          rcases hlongN N hNS with h | h
          · have hNHp : N ∈ Hp F L := by
              rcases (hSF N hNS).2 with h' | h'
              · exact h'
              · have := wl_sdiff hE hw h'
                omega
            exact mem_union_left _ (mem_filter.2 ⟨hanc a ha N hNS haN hNHp, hNM, h⟩)
          · exact mem_union_right _ (mem_filter.2 ⟨mem_thru.2 ⟨hinF N hNS, haN⟩, h⟩)
        have e1 := anchor_long g h5 haL (hMa a ha) h1
        exact le_trans (card_le_card hsub) (le_trans (card_union_le _ _) (add_le_add e1 (hmeet1 a ha)))
      have hc := conf_le S M _ _ hy ha
      have hk : (M \ L).card = 3 ∨ (M \ L).card = 4 := by omega
      rcases hk with hk | hk <;> rw [hk] at hc hsplit <;> omega
    · -- fase 0
      have hk : (M \ L).card = 2 := by omega
      have hy : ∀ y ∈ M \ L, (Nb S M y).card ≤ 4 := by
        intro y hy
        have hyL := (mem_sdiff.1 hy).2
        have hsub : Nb S M y ⊆ (thru (Hp F L) y).erase M := by
          intro N hN
          obtain ⟨hNS, hNM, hyN⟩ := mem_filter.1 hN
          exact mem_erase.2 ⟨hNM, mem_thru.2 ⟨hyHp y hy N hNS hyN, hyN⟩⟩
        have hc := card_le_card hsub
        rw [card_erase_of_mem (hMy y hy), thru_hp_out g hyL] at hc
        have hd : ¬ 6 ≤ d F L y := fun h6 => hyH y hy (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hyL⟩, h6⟩)
        omega
      have ha : ∀ a ∈ M ∩ L, (Nb S M a).card ≤ 3 := by
        intro a ha
        have haL := (mem_inter.1 ha).2
        have hsub : Nb S M a ⊆ (thru (Anc F L) a).erase M ∪
            (thru F a).filter (fun N => ¬ Disjoint N (H67 F L)) := by
          intro N hN
          obtain ⟨hNS, hNM, haN⟩ := mem_filter.1 hN
          rcases (hSF N hNS).2 with h | h
          · exact mem_union_left _ (mem_erase.2 ⟨hNM, hanc a ha N hNS haN h⟩)
          · exact mem_union_right _ (mem_filter.2 ⟨mem_thru.2 ⟨hinF N hNS, haN⟩, wl_meets hE hw h⟩)
        have hc := le_trans (card_le_card hsub) (le_trans (card_union_le _ _) (add_le_add le_rfl (hmeet1 a ha)))
        rw [card_erase_of_mem (hMa a ha)] at hc
        have r4 := r_le_four g hL h5 haL
        unfold r at r4
        by_cases hex : ∃ N ∈ S, N ∈ Wl Pr ∧ a ∈ N
        · -- een w-rand door a: (a, w) ∈ E, dus r(a) ≤ 3
          obtain ⟨N, -, hNW, haN⟩ := hex
          obtain ⟨e, he, rfl, h1, h2, -, -⟩ := wl_cases hE hw hNW
          have hae : a = e.1 := by
            rcases mem_insert.1 haN with h | h
            · exact h
            · exact absurd ((mem_singleton.1 h) ▸ haL) h2
          have r3 := r_le_three_of_cross g hL h5 (hae ▸ hE he : (a, e.2) ∈ E F L)
          unfold r at r3
          have := hmeet1 a ha
          omega
        · -- geen w-rand door a in S: alleen verankerde lijnen
          have hsub2 : Nb S M a ⊆ (thru (Anc F L) a).erase M := by
            intro N hN
            obtain ⟨hNS, hNM, haN⟩ := mem_filter.1 hN
            rcases (hSF N hNS).2 with h | h
            · exact mem_erase.2 ⟨hNM, hanc a ha N hNS haN h⟩
            · exact absurd ⟨N, hNS, h, haN⟩ hex
          have hc2 := card_le_card hsub2
          rw [card_erase_of_mem (hMa a ha)] at hc2
          omega
      have hc := conf_le S M _ _ hy ha
      rw [hk] at hc
      omega

end

/-! ## De w-tak via `assemble5` -/

/-- **A4, w-tak.** Elke rand van Pr gaat naar H67 (dus Pr bestaat uit w-randen, of is leeg) en ¬A5: F is
13-kleurbaar. Omvat de tak Pr = ∅. -/
theorem a4_wster {F : Finset Line} {L : Line} {M0 : Finset Line}
    (g : Space F) (hL : L ∈ F) (h5 : L.card = 5)
    (hshort : ∀ M ∈ F, M ≠ L → M.card ≤ 4) (hH : (H67 F L).card ≤ 1)
    (hM0F : M0 ⊆ Out F L) (hM0 : ∀ M ∈ M0, ∀ N ∈ M0, M ≠ N → Disjoint M N)
    (hPrw : ∀ e ∈ PrRule F L M0, e.2 ∈ H67 F L) (hrest : ¬ A5 F L M0) :
    EFL13Completion.Colorable F := by
  classical
  set Pr := PrRule F L M0 with hPrdef
  have hE : Pr ⊆ E F L := filter_subset _ _
  have hM0L : ∀ M ∈ M0, Disjoint M L := fun M hM => (mem_filter.1 (hM0F hM)).2
  have hLHp : L ∈ Hp F L := mem_filter.2 ⟨hL, Or.inl rfl⟩
  have hM0Hp : ∀ M ∈ M0, M ∈ Hp F L := by
    intro M hM
    have hMF := (mem_filter.1 (hM0F hM)).1
    refine mem_filter.2 ⟨hMF, Or.inr ?_⟩
    rw [sdiff_eq_self_of_disjoint (hM0L M hM)]
    exact g.size M hMF
  have hpal : (univ.erase (0 : Fin 13)).card = 12 := by decide
  obtain ⟨c, cfix, -, cprop⟩ := greedy_deg (Hp F L ∪ Wl Pr) (insert L M0) (fun _ => 0) (univ.erase 0)
    (fun _ => ∅)
    (by
      intro S hS hne
      have hS' : S ⊆ (Hp F L ∪ Wl Pr).erase L := by
        intro N hN
        obtain ⟨h1, h2⟩ := mem_sdiff.1 (hS hN)
        exact mem_erase.2 ⟨fun e => h2 (e ▸ mem_insert_self _ _), h1⟩
      obtain ⟨M, hM, hlt⟩ := degen_w g hL h5 hshort hH hE hPrw S hS' hne
      refine ⟨M, hM, ?_⟩
      have h0 : (univ.erase (0 : Fin 13)) ∩
          (((Hp F L ∪ Wl Pr).filter (fun N => N ∈ insert L M0 ∧ Conf M N)).image (fun _ => (0 : Fin 13)) ∪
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
  set cp : P × P → Fin 13 := fun e => c ({e.1, e.2} : Line) with hcp
  have hWl : ∀ e ∈ Pr, ({e.1, e.2} : Line) ∈ Hp F L ∪ Wl Pr := fun e he =>
    mem_union_right _ (mem_image.2 ⟨e, he, rfl⟩)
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
  have hnot := (not_or.1 hrest).1
  have h1 : ∀ e ∈ E F L \ Pr, ¬ (7 + xc M0 e.2 < r F L e.1 + pa Pr e.1 + o F L e.2 ∨
      4 + r F L e.1 + ex F L e.1 + xc M0 e.2 < d F L e.2 + qx Pr e.2) := fun e he h => hnot ⟨e, he, h⟩
  refine assemble5 g hL h5 c Pr hE cp
    (fun M hM N hN hne hnd => cprop M (mem_union_left _ hM) N (mem_union_left _ hN) ⟨hne, hnd⟩) ?_ ?_ ?_ ?_
  · -- properP: twee randen met een gemeenschappelijk eindpunt hebben verschillende lijnen die elkaar snijden
    intro e he f hf hef hsh
    obtain ⟨ea, ex', -⟩ := mem_E.1 (hE he)
    obtain ⟨fa, fx, -⟩ := mem_E.1 (hE hf)
    refine cprop _ (hWl e he) _ (hWl f hf) ⟨?_, ?_⟩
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
  · -- mixed: een Hp-lijn door een eindpunt van e is niet de lijn van e
    intro e he M hM hmem
    obtain ⟨ea, ex', -⟩ := mem_E.1 (hE he)
    refine cprop M (mem_union_left _ hM) _ (hWl e he) ⟨?_, ?_⟩
    · intro heq
      exact wl_not_hp hE hPrw (mem_image.2 ⟨e, he, rfl⟩) (heq ▸ hM)
    · rcases hmem with h | h
      · exact not_disjoint_iff.2 ⟨e.1, h, by simp⟩
      · exact not_disjoint_iff.2 ⟨e.2, h, by simp⟩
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
theorem a4_wster_deelI {F : Finset Line} {L : Line} {M0 : Finset Line}
    (h : DeelI F L M0) (hPrw : ∀ e ∈ PrRule F L M0, e.2 ∈ H67 F L) (hrest : ¬ A5 F L M0) :
    EFL13Completion.Colorable F := by
  obtain ⟨g, hL, h5, hshort, -, hH, ⟨hM0F, hM0, -⟩, -⟩ := h
  exact a4_wster g hL h5 hshort hH hM0F hM0 hPrw hrest

end EFLDegenW

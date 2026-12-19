module
public import EFL13.R6.K0Heavy
@[expose] public section

/-!
# Matchinglemma op zeven buitenpunten voor de rang-6-categorie c0

Antigravity — Gemini 4 Neon (Extra High), 6 december 2026. Privé.

Zonder enumeratie over de 23 buitenruimten bewijzen we rechtstreeks vanuit `LL.Space F` met
`L.card = 6` dat elke verzameling `D ⊆ univ \ L` van hoogstens vier buitenpunten met
`o F L x ≥ 4` voor alle `x ∈ D` gedekt wordt door een paarsgewijs disjuncte deelverzameling
`M0 ⊆ Out F L` (`exists_out_matching_cover_le4`).
-/

namespace EFL13K0Census
open Finset LL EFL13C9Census

section Matching
variable {F : Finset Line} {L : Line}

/-- De buitenlijnen door `x ∉ L` verbruiken disjuncte delen van de 6 overige buitenpunten. -/
theorem out_erase_sum_le (g : Space F) (h6 : L.card = 6) {x : P} (hx : x ∉ L) :
    ∑ M ∈ thru (Out F L) x, (M.erase x).card ≤ 6 := by
  set T := thru (Out F L) x
  have pd : (T : Set Line).PairwiseDisjoint (fun M => M.erase x) := by
    intro M hM N hN ne
    rw [Function.onFun, disjoint_left]
    intro y yM yN
    exact ne (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1
      (ne_of_mem_erase yM).symm (mem_thru.1 hM).2 (mem_of_mem_erase yM)
      (mem_thru.1 hN).2 (mem_of_mem_erase yN))
  have sub : T.biUnion (fun M => M.erase x) ⊆ (univ \ L).erase x := by
    intro y hy
    obtain ⟨M, hM, yM⟩ := mem_biUnion.1 hy
    exact mem_erase.2 ⟨ne_of_mem_erase yM,
      mem_sdiff.2 ⟨mem_univ _, disjoint_left.1 (mem_filter.1 (mem_thru.1 hM).1).2 (mem_of_mem_erase yM)⟩⟩
  have hb := card_le_card sub
  rw [card_biUnion pd, card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hx⟩),
    card_outside_seven h6] at hb
  exact hb

/-- Een buitenlijn door een punt met `o ≥ 4` heeft grootte hoogstens 4. -/
theorem out_card_le_four_of_o4 (g : Space F) (h6 : L.card = 6) {x : P} (hx : x ∉ L)
    (ho : 4 ≤ o F L x) {M : Line} (hM : M ∈ Out F L) (hxM : x ∈ M) : M.card ≤ 4 := by
  set T := thru (Out F L) x
  have hMT : M ∈ T := mem_thru.2 ⟨hM, hxM⟩
  have hsum : ∑ M ∈ T, (M.erase x).card ≤ 6 := out_erase_sum_le g h6 hx
  rw [← add_sum_erase _ _ hMT] at hsum
  have hrest : (T.erase M).card * 1 ≤ ∑ N ∈ T.erase M, (N.erase x).card := by
    refine card_nsmul_le_sum _ _ 1 (fun N hN => ?_)
    have hNT := mem_of_mem_erase hN
    have hsz := g.size N (mem_filter.1 (mem_thru.1 hNT).1).1
    rw [card_erase_of_mem (mem_thru.1 hNT).2]
    omega
  have her : (T.erase M).card = o F L x - 1 := by
    rw [card_erase_of_mem hMT]; rfl
  have hMe : (M.erase x).card = M.card - 1 := card_erase_of_mem hxM
  omega

/-- Ligt `x ∉ L` met `o ≥ 4` op een buiten-4-lijn `M`, dan is `{x, y} ∈ Out F L` voor elk
buitenpunt `y ∉ M`. -/
theorem out_pair_of_card4 (g : Space F) (h6 : L.card = 6) {x : P} (hx : x ∉ L)
    (ho : 4 ≤ o F L x) {M : Line} (hM : M ∈ Out F L) (hxM : x ∈ M) (hM4 : M.card = 4)
    {y : P} (hy : y ∉ L) (hyM : y ∉ M) : ({x, y} : Line) ∈ Out F L := by
  set T := (thru (Out F L) x).erase M
  have hMT : M ∈ thru (Out F L) x := mem_thru.2 ⟨hM, hxM⟩
  have hTge : 3 ≤ T.card := by
    have : T.card = o F L x - 1 := by rw [card_erase_of_mem hMT]; rfl
    omega
  have pd : (T : Set Line).PairwiseDisjoint (fun N => N.erase x) := by
    intro A hA B hB ne
    rw [Function.onFun, disjoint_left]
    intro z zA zB
    have hAT := mem_of_mem_erase hA
    have hBT := mem_of_mem_erase hB
    exact ne (g.eq (mem_filter.1 (mem_thru.1 hAT).1).1 (mem_filter.1 (mem_thru.1 hBT).1).1
      (ne_of_mem_erase zA).symm (mem_thru.1 hAT).2 (mem_of_mem_erase zA)
      (mem_thru.1 hBT).2 (mem_of_mem_erase zB))
  have sub : T.biUnion (fun N => N.erase x) ⊆ (univ \ L) \ M := by
    intro z hz
    obtain ⟨N, hNT, hzN⟩ := mem_biUnion.1 hz
    have hN0 := mem_of_mem_erase hNT
    have hNM : N ≠ M := ne_of_mem_erase hNT
    refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _,
      disjoint_left.1 (mem_filter.1 (mem_thru.1 hN0).1).2 (mem_of_mem_erase hzN)⟩, fun hzM => ?_⟩
    exact hNM (g.eq (mem_filter.1 (mem_thru.1 hN0).1).1 (mem_filter.1 hM).1
      (ne_of_mem_erase hzN).symm (mem_thru.1 hN0).2 (mem_of_mem_erase hzN) hxM hzM)
  have hMsub : M ⊆ univ \ L := fun z hz =>
    mem_sdiff.2 ⟨mem_univ _, disjoint_left.1 (mem_filter.1 hM).2 hz⟩
  have hrem3 : ((univ \ L) \ M).card = 3 := by
    rw [card_sdiff_of_subset hMsub, card_outside_seven h6, hM4]
  have hsum_le : ∑ N ∈ T, (N.erase x).card ≤ 3 := by
    have := card_le_card sub
    rw [card_biUnion pd, hrem3] at this
    exact this
  have hge1 : ∀ N ∈ T, 1 ≤ (N.erase x).card := fun N hN => by
    have hN0 := mem_of_mem_erase hN
    have hsz := g.size N (mem_filter.1 (mem_thru.1 hN0).1).1
    rw [card_erase_of_mem (mem_thru.1 hN0).2]
    omega
  have hlow : T.card * 1 ≤ ∑ N ∈ T, (N.erase x).card := card_nsmul_le_sum T _ 1 hge1
  have hT3 : T.card = 3 := by omega
  have heq : T.biUnion (fun N => N.erase x) = (univ \ L) \ M := by
    apply eq_of_subset_of_card_le sub
    rw [card_biUnion pd, hrem3]
    omega
  have hy_in : y ∈ T.biUnion (fun N => N.erase x) := by
    rw [heq]; exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, hy⟩, hyM⟩
  obtain ⟨N, hNT, hyN⟩ := mem_biUnion.1 hy_in
  have hN1 : (N.erase x).card = 1 := by
    have h1 := hge1 N hNT
    have hrest : (T.erase N).card * 1 ≤ ∑ K ∈ T.erase N, (K.erase x).card :=
      card_nsmul_le_sum _ _ 1 (fun K hK => hge1 K (mem_of_mem_erase hK))
    rw [← add_sum_erase _ _ hNT] at hsum_le
    rw [card_erase_of_mem hNT, hT3] at hrest
    omega
  have hNeq : N = {x, y} := by
    have hN0 := mem_of_mem_erase hNT
    have hxN := (mem_thru.1 hN0).2
    have hxy : x ≠ y := (ne_of_mem_erase hyN).symm
    have hcard : N.card = 2 := by rw [card_erase_of_mem hxN] at hN1; omega
    apply (eq_of_subset_of_card_le _ (by rw [hcard, card_pair hxy])).symm
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact hxN
    · rw [mem_singleton.1 hz]; exact mem_of_mem_erase hyN
  rw [← hNeq]
  exact (mem_thru.1 (mem_of_mem_erase hNT)).1

/-- Elk punt `x ∉ L` met `o ≥ 4` ligt op minstens één buiten-2-lijn. -/
theorem exists_out_card2_of_o4 (g : Space F) (h6 : L.card = 6) {x : P} (hx : x ∉ L)
    (ho : 4 ≤ o F L x) : ∃ M ∈ Out F L, x ∈ M ∧ M.card = 2 := by
  classical
  set T := thru (Out F L) x
  set T2 := T.filter (fun M => M.card = 2)
  have hsum : ∑ M ∈ T, (M.erase x).card ≤ 6 := out_erase_sum_le g h6 hx
  have hsplit : T2.card + (T.filter (fun M => ¬ M.card = 2)).card = T.card :=
    card_filter_add_card_filter_not (s := T) (fun M => M.card = 2)
  have hlow : T2.card + 2 * (T.filter (fun M => ¬ M.card = 2)).card ≤
      ∑ M ∈ T, (M.erase x).card := by
    rw [← sum_filter_add_sum_filter_not T (fun M => M.card = 2)]
    apply Nat.add_le_add
    · have := card_nsmul_le_sum T2 (fun M => (M.erase x).card) 1 (fun M hM => by
        have hMT := (mem_filter.1 hM).1
        have h2 := (mem_filter.1 hM).2
        rw [card_erase_of_mem (mem_thru.1 hMT).2]; omega)
      simpa using this
    · have := card_nsmul_le_sum (T.filter (fun M => ¬ M.card = 2)) (fun M => (M.erase x).card) 2
        (fun M hM => by
          have hMT := (mem_filter.1 hM).1
          have hne2 := (mem_filter.1 hM).2
          have hsz := g.size M (mem_filter.1 (mem_thru.1 hMT).1).1
          rw [card_erase_of_mem (mem_thru.1 hMT).2]; omega)
      simpa [mul_comm] using this
  have hpos : 0 < T2.card := by
    have : 4 ≤ T.card := ho
    omega
  obtain ⟨M, hM⟩ := card_pos.1 hpos
  obtain ⟨hMT, h2⟩ := mem_filter.1 hM
  exact ⟨M, (mem_thru.1 hMT).1, (mem_thru.1 hMT).2, h2⟩

/-- Het aantal buitenlijnen door `y ∉ S` die een verzameling `S` raken is hoogstens `S.card`. -/
theorem out_meet_card_le (g : Space F) {y : P} {S : Finset P} (hyS : y ∉ S) :
    ((thru (Out F L) y).filter (fun N => ¬ Disjoint N S)).card ≤ S.card := by
  apply countVia _ S (fun N z => z ∈ N)
  · intro N hN
    obtain ⟨z, hzN, hzS⟩ := not_disjoint_iff.1 (mem_filter.1 hN).2
    exact ⟨z, hzS, hzN⟩
  · intro M hM N hN z hzS hzM hzN
    have hyz : y ≠ z := fun e => hyS (e ▸ hzS)
    exact g.eq (mem_filter.1 (mem_thru.1 (mem_filter.1 hM).1).1).1
      (mem_filter.1 (mem_thru.1 (mem_filter.1 hN).1).1).1 hyz
      (mem_thru.1 (mem_filter.1 hM).1).2 hzM
      (mem_thru.1 (mem_filter.1 hN).1).2 hzN

/-- Een punt `y ∉ S` met `o ≥ 4` en `S.card ≤ 3` heeft een buitenlijn disjunct van `S`. -/
theorem exists_disjoint_out_of_card_le3 (g : Space F) {y : P} (ho : 4 ≤ o F L y)
    {S : Finset P} (hyS : y ∉ S) (hS : S.card ≤ 3) :
    ∃ N ∈ Out F L, y ∈ N ∧ Disjoint N S := by
  classical
  set T := thru (Out F L) y
  have hsplit : (T.filter (fun N => Disjoint N S)).card +
      (T.filter (fun N => ¬ Disjoint N S)).card = T.card :=
    card_filter_add_card_filter_not (s := T) (fun N => Disjoint N S)
  have hmeet : (T.filter (fun N => ¬ Disjoint N S)).card ≤ S.card :=
    out_meet_card_le (F := F) (L := L) g hyS
  have hpos : 0 < (T.filter (fun N => Disjoint N S)).card := by
    have : 4 ≤ T.card := ho
    omega
  obtain ⟨N, hN⟩ := card_pos.1 hpos
  obtain ⟨hNT, hdisj⟩ := mem_filter.1 hN
  exact ⟨N, (mem_thru.1 hNT).1, (mem_thru.1 hNT).2, hdisj⟩

/-- Hulplemma: als alle lijnen in `T ⊆ thru (Out F L) x` liggen binnen `insert x R` en
`R.card ≤ T.card`, dan is `{x, y} ∈ Out F L` voor elk `y ∈ R`. -/
theorem out_pairs_of_subset_insert (g : Space F) {x : P} {T : Finset Line}
    (hTsub : T ⊆ thru (Out F L) x) {R : Finset P} (hxR : x ∉ R)
    (hsub : ∀ N ∈ T, N.erase x ⊆ R) (hcard : R.card ≤ T.card) :
    ∀ y ∈ R, ({x, y} : Line) ∈ Out F L := by
  have pd : (T : Set Line).PairwiseDisjoint (fun N => N.erase x) := by
    intro A hA B hB ne
    rw [Function.onFun, disjoint_left]
    intro z zA zB
    have hAT := hTsub hA
    have hBT := hTsub hB
    exact ne (g.eq (mem_filter.1 (mem_thru.1 hAT).1).1 (mem_filter.1 (mem_thru.1 hBT).1).1
      (ne_of_mem_erase zA).symm (mem_thru.1 hAT).2 (mem_of_mem_erase zA)
      (mem_thru.1 hBT).2 (mem_of_mem_erase zB))
  have hbi : T.biUnion (fun N => N.erase x) ⊆ R := by
    intro z hz
    obtain ⟨N, hNT, hzN⟩ := mem_biUnion.1 hz
    exact hsub N hNT hzN
  have hge1 : ∀ N ∈ T, 1 ≤ (N.erase x).card := fun N hN => by
    have hNT := hTsub hN
    have hsz := g.size N (mem_filter.1 (mem_thru.1 hNT).1).1
    rw [card_erase_of_mem (mem_thru.1 hNT).2]
    omega
  have hsum_le : ∑ N ∈ T, (N.erase x).card ≤ R.card := by
    have := card_le_card hbi
    rwa [card_biUnion pd] at this
  have hlow : T.card * 1 ≤ ∑ N ∈ T, (N.erase x).card := card_nsmul_le_sum T _ 1 hge1
  have hTeq : T.card = R.card := by omega
  have heq : T.biUnion (fun N => N.erase x) = R := by
    apply eq_of_subset_of_card_le hbi
    rw [card_biUnion pd]
    omega
  intro y hyR
  have hy_in : y ∈ T.biUnion (fun N => N.erase x) := by rw [heq]; exact hyR
  obtain ⟨N, hNT, hyN⟩ := mem_biUnion.1 hy_in
  have hN1 : (N.erase x).card = 1 := by
    have h1 := hge1 N hNT
    have hrest : (T.erase N).card * 1 ≤ ∑ K ∈ T.erase N, (K.erase x).card :=
      card_nsmul_le_sum _ _ 1 (fun K hK => hge1 K (mem_of_mem_erase hK))
    rw [← add_sum_erase _ _ hNT] at hsum_le
    rw [card_erase_of_mem hNT, hTeq] at hrest
    omega
  have hNeq : N = {x, y} := by
    have hxN := (mem_thru.1 (hTsub hNT)).2
    have hxy : x ≠ y := fun e => hxR (e ▸ hyR)
    have h2 : N.card = 2 := by rw [card_erase_of_mem hxN] at hN1; omega
    apply (eq_of_subset_of_card_le _ (by rw [h2, card_pair hxy])).symm
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact hxN
    · rw [mem_singleton.1 hz]; exact mem_of_mem_erase hyN
  rw [← hNeq]
  exact (mem_thru.1 (hTsub hNT)).1

/-- Hulplemma voor een buiten-2-lijn `{u, v} ⊆ D` bij `|D| = 4`: dek de twee resterende punten
`a, b ∈ D` disjunct van `{u, v}`. -/
private theorem cover_four_of_out2 (g : Space F) (h6 : L.card = 6) {D : Finset P}
    (hDX : D ⊆ univ \ L) (hD4 : D.card = 4) (ho : ∀ x ∈ D, 4 ≤ o F L x)
    {M1 : Line} (hM1 : M1 ∈ Out F L) (hM1_2 : M1.card = 2) (hM1_sub : M1 ⊆ D) :
    ∃ M0 ⊆ Out F L, IsMatch M0 ∧ ∀ x ∈ D, ∃ M ∈ M0, x ∈ M := by
  classical
  have hrem2 : (D \ M1).card = 2 := by
    rw [card_sdiff_of_subset hM1_sub, hD4, hM1_2]
  obtain ⟨a, b, hab, hDM1⟩ := card_eq_two.1 hrem2
  have haDM : a ∈ D \ M1 := hDM1 ▸ mem_insert_self a {b}
  have hbDM : b ∈ D \ M1 := hDM1 ▸ mem_insert_of_mem (mem_singleton_self b)
  have haD : a ∈ D := (mem_sdiff.1 haDM).1
  have haM : a ∉ M1 := (mem_sdiff.1 haDM).2
  have hbD : b ∈ D := (mem_sdiff.1 hbDM).1
  have hbM : b ∉ M1 := (mem_sdiff.1 hbDM).2
  set Ta := (thru (Out F L) a).filter (fun N => Disjoint N M1)
  set Tb := (thru (Out F L) b).filter (fun N => Disjoint N M1)
  have hTa_ge : 2 ≤ Ta.card := by
    have hsp : Ta.card + ((thru (Out F L) a).filter (fun N => ¬ Disjoint N M1)).card =
        (thru (Out F L) a).card :=
      card_filter_add_card_filter_not (s := thru (Out F L) a) (fun N => Disjoint N M1)
    have hm : ((thru (Out F L) a).filter (fun N => ¬ Disjoint N M1)).card ≤ M1.card := by
      convert out_meet_card_le (F := F) (L := L) g haM
    have hoa := ho a haD
    unfold o at hoa
    omega
  have hTb_ge : 2 ≤ Tb.card := by
    have hsp : Tb.card + ((thru (Out F L) b).filter (fun N => ¬ Disjoint N M1)).card =
        (thru (Out F L) b).card :=
      card_filter_add_card_filter_not (s := thru (Out F L) b) (fun N => Disjoint N M1)
    have hm : ((thru (Out F L) b).filter (fun N => ¬ Disjoint N M1)).card ≤ M1.card := by
      convert out_meet_card_le (F := F) (L := L) g hbM
    have hob := ho b hbD
    unfold o at hob
    omega
  by_cases hjoin : ∃ N ∈ Ta, b ∈ N
  · obtain ⟨M2, hM2Ta, hbM2⟩ := hjoin
    obtain ⟨hM2t, hdisj⟩ := mem_filter.1 hM2Ta
    refine ⟨{M1, M2}, ?_, match_two hdisj.symm, ?_⟩
    · intro N hN
      rcases mem_insert.1 hN with rfl | hN
      · exact hM1
      · rw [mem_singleton.1 hN]; exact (mem_thru.1 hM2t).1
    · intro x hx
      by_cases hxM : x ∈ M1
      · exact ⟨M1, mem_insert_self _ _, hxM⟩
      · have hxab : x ∈ ({a, b} : Finset P) := hDM1 ▸ mem_sdiff.2 ⟨hx, hxM⟩
        rcases mem_insert.1 hxab with rfl | hxab
        · exact ⟨M2, mem_insert_of_mem (mem_singleton_self _), (mem_thru.1 hM2t).2⟩
        · rw [mem_singleton.1 hxab]
          exact ⟨M2, mem_insert_of_mem (mem_singleton_self _), hbM2⟩
  · push Not at hjoin
    -- Elke lijn in Ta vermijdt M1 én b, dus N.erase a ⊆ (univ \ L) \ D (grootte 3).
    have hR3 : ((univ \ L) \ D).card = 3 := by
      rw [card_sdiff_of_subset hDX, card_outside_seven h6, hD4]
    have hTa_sub : ∀ N ∈ Ta, N.erase a ⊆ (univ \ L) \ D := by
      intro N hN z hz
      obtain ⟨hNt, hdisj⟩ := mem_filter.1 hN
      have hzN := mem_of_mem_erase hz
      have hza := ne_of_mem_erase hz
      have hzL : z ∉ L := disjoint_left.1 (mem_filter.1 (mem_thru.1 hNt).1).2 hzN
      refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, hzL⟩, fun hzD => ?_⟩
      have hzM : z ∉ M1 := disjoint_left.1 hdisj hzN
      have hzab : z ∈ ({a, b} : Finset P) := hDM1 ▸ mem_sdiff.2 ⟨hzD, hzM⟩
      rcases mem_insert.1 hzab with rfl | hzab
      · exact hza rfl
      · rw [mem_singleton.1 hzab] at hzN
        exact hjoin N hN hzN
    have hpd_a : (Ta : Set Line).PairwiseDisjoint (fun N => N.erase a) := by
      intro A hA B hB ne
      rw [Function.onFun, disjoint_left]
      intro z zA zB
      have hAt := (mem_filter.1 hA).1
      have hBt := (mem_filter.1 hB).1
      exact ne (g.eq (mem_filter.1 (mem_thru.1 hAt).1).1 (mem_filter.1 (mem_thru.1 hBt).1).1
        (ne_of_mem_erase zA).symm (mem_thru.1 hAt).2 (mem_of_mem_erase zA)
        (mem_thru.1 hBt).2 (mem_of_mem_erase zB))
    have hsum_a : ∑ N ∈ Ta, (N.erase a).card ≤ 3 := by
      have hbi : Ta.biUnion (fun N => N.erase a) ⊆ (univ \ L) \ D := by
        intro z hz; obtain ⟨N, hN, hzN⟩ := mem_biUnion.1 hz; exact hTa_sub N hN hzN
      have := card_le_card hbi
      rwa [card_biUnion hpd_a, hR3] at this
    -- Minstens één lijn Na ∈ Ta heeft (Na.erase a).card = 1, dus Na = {a, y}.
    have hex_Na : ∃ Na ∈ Ta, (Na.erase a).card = 1 := by
      by_contra hno
      push Not at hno
      have h2 : Ta.card * 2 ≤ ∑ N ∈ Ta, (N.erase a).card := by
        refine card_nsmul_le_sum Ta _ 2 (fun N hN => ?_)
        have hNt := (mem_filter.1 hN).1
        have hsz := g.size N (mem_filter.1 (mem_thru.1 hNt).1).1
        have hne1 := hno N hN
        rw [card_erase_of_mem (mem_thru.1 hNt).2] at hne1 ⊢
        omega
      omega
    obtain ⟨Na, hNaTa, hNa1⟩ := hex_Na
    obtain ⟨y, hyNa⟩ := card_eq_one.1 hNa1
    have hy_in : y ∈ Na.erase a := hyNa ▸ mem_singleton_self y
    have hya : y ≠ a := ne_of_mem_erase hy_in
    have hyXD : y ∈ (univ \ L) \ D := hTa_sub Na hNaTa hy_in
    have hyb : y ≠ b := fun e => (mem_sdiff.1 hyXD).2 (e ▸ hbD)
    -- Onder de ≥ 2 lijnen in Tb kan er hoogstens één door y gaan (lineariteit bij b).
    have hy_tb_le : (Tb.filter (fun N => y ∈ N)).card ≤ 1 := by
      rw [card_le_one]
      intro A hA B hB
      have hAt := (mem_filter.1 (mem_filter.1 hA).1).1
      have hBt := (mem_filter.1 (mem_filter.1 hB).1).1
      exact g.eq (mem_filter.1 (mem_thru.1 hAt).1).1 (mem_filter.1 (mem_thru.1 hBt).1).1
        hyb.symm (mem_thru.1 hAt).2 (mem_filter.1 hA).2
        (mem_thru.1 hBt).2 (mem_filter.1 hB).2
    have hsp_b := card_filter_add_card_filter_not (s := Tb) (fun N => y ∈ N)
    have hpos_b : 0 < (Tb.filter (fun N => y ∉ N)).card := by omega
    obtain ⟨Nb, hNb⟩ := card_pos.1 hpos_b
    obtain ⟨hNbTb, hyNb⟩ := mem_filter.1 hNb
    have hdisj_a1 : Disjoint M1 Na := (mem_filter.1 hNaTa).2.symm
    have hdisj_b1 : Disjoint M1 Nb := (mem_filter.1 hNbTb).2.symm
    have hdisj_ab : Disjoint Na Nb := by
      rw [disjoint_left]
      intro z hzNa hzNb
      by_cases hza : z = a
      · rw [hza] at hzNb
        have hNbTa : Nb ∈ Ta := mem_filter.2 ⟨mem_thru.2 ⟨(mem_thru.1 (mem_filter.1 hNbTb).1).1, hzNb⟩,
          (mem_filter.1 hNbTb).2⟩
        exact hjoin Nb hNbTa (mem_thru.1 (mem_filter.1 hNbTb).1).2
      · have hzy : z ∈ ({y} : Finset P) := hyNa ▸ mem_erase.2 ⟨hza, hzNa⟩
        rw [mem_singleton.1 hzy] at hzNb
        exact hyNb hzNb
    refine ⟨{M1, Na, Nb}, ?_, match_three hdisj_a1 hdisj_b1 hdisj_ab, ?_⟩
    · intro N hN
      simp only [mem_insert, mem_singleton] at hN
      rcases hN with rfl | rfl | rfl
      · exact hM1
      · exact (mem_thru.1 (mem_filter.1 hNaTa).1).1
      · exact (mem_thru.1 (mem_filter.1 hNbTb).1).1
    · intro x hx
      by_cases hxM : x ∈ M1
      · exact ⟨M1, mem_insert_self _ _, hxM⟩
      · have hxab : x ∈ ({a, b} : Finset P) := hDM1 ▸ mem_sdiff.2 ⟨hx, hxM⟩
        rcases mem_insert.1 hxab with rfl | hxab
        · exact ⟨Na, mem_insert_of_mem (mem_insert_self _ _), (mem_thru.1 (mem_filter.1 hNaTa).1).2⟩
        · rw [mem_singleton.1 hxab]
          exact ⟨Nb, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
            (mem_thru.1 (mem_filter.1 hNbTb).1).2⟩

/-- **Matchinglemma (`|D| ≤ 4`, `o ≥ 4`).** Elke verzameling `D ⊆ univ \ L` van hoogstens
vier buitenpunten met buitengraad minstens 4 wordt gedekt door een disjuncte `M0 ⊆ Out F L`. -/
theorem exists_out_matching_cover_le4 (g : Space F) (h6 : L.card = 6)
    (D : Finset P) (hDX : D ⊆ univ \ L) (hD4 : D.card ≤ 4)
    (ho : ∀ x ∈ D, 4 ≤ o F L x) :
    ∃ M0 ⊆ Out F L, IsMatch M0 ∧ ∀ x ∈ D, ∃ M ∈ M0, x ∈ M := by
  classical
  have hD_notL : ∀ x ∈ D, x ∉ L := fun x hx => (mem_sdiff.1 (hDX hx)).2
  have hcases : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 ∨ D.card = 3 ∨ D.card = 4 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  -- Geval |D| = 0
  · refine ⟨∅, empty_subset _, by simp [IsMatch], fun x hx => ?_⟩
    rw [card_eq_zero.1 h0] at hx
    exact absurd hx (notMem_empty _)
  -- Geval |D| = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.1 h1
    have hx : x ∈ ({x} : Finset P) := mem_singleton_self x
    have hox : 0 < (thru (Out F L) x).card := by
      have := ho x hx; unfold o at this; omega
    obtain ⟨M, hMT⟩ := card_pos.1 hox
    refine ⟨{M}, singleton_subset_iff.2 (mem_thru.1 hMT).1, by simp [IsMatch], ?_⟩
    intro z hz
    rw [mem_singleton.1 hz]
    exact ⟨M, mem_singleton_self M, (mem_thru.1 hMT).2⟩
  -- Geval |D| = 2
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
    have hxD : x ∈ ({x, y} : Finset P) := mem_insert_self _ _
    have hyD : y ∈ ({x, y} : Finset P) := mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨M1, hM1, hxM1, hM1_2⟩ :=
      exists_out_card2_of_o4 g h6 (hD_notL x hxD) (ho x hxD)
    by_cases hyM1 : y ∈ M1
    · refine ⟨{M1}, singleton_subset_iff.2 hM1, by simp [IsMatch], ?_⟩
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact ⟨M1, mem_singleton_self _, hxM1⟩
      · rw [mem_singleton.1 hz]; exact ⟨M1, mem_singleton_self _, hyM1⟩
    · obtain ⟨M2, hM2, hyM2, hdisj⟩ :=
        exists_disjoint_out_of_card_le3 (F := F) (L := L) g (ho y hyD) hyM1 (by omega)
      refine ⟨{M1, M2}, ?_, match_two hdisj.symm, ?_⟩
      · intro N hN
        rcases mem_insert.1 hN with rfl | hN
        · exact hM1
        · rw [mem_singleton.1 hN]; exact hM2
      · intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact ⟨M1, mem_insert_self _ _, hxM1⟩
        · rw [mem_singleton.1 hz]; exact ⟨M2, mem_insert_of_mem (mem_singleton_self _), hyM2⟩
  -- Geval |D| = 3
  · by_cases hhit : ∃ M ∈ Out F L, 2 ≤ (M ∩ D).card
    · obtain ⟨M1, hM1, h2int⟩ := hhit
      by_cases hcov : D ⊆ M1
      · exact ⟨{M1}, singleton_subset_iff.2 hM1, by simp [IsMatch],
          fun z hz => ⟨M1, mem_singleton_self _, hcov hz⟩⟩
      · have hDM1_1 : (D \ M1).card = 1 := by
          have hsub : M1 ∩ D ⊆ D := inter_subset_right
          have hlt : (M1 ∩ D).card < D.card := by
            apply card_lt_card
            refine ⟨hsub, fun h => hcov (fun z hz => (mem_inter.1 (h hz)).1)⟩
          have hsp : (D \ M1).card + (M1 ∩ D).card = D.card := by
            have e : D \ M1 = D \ (M1 ∩ D) := by ext z; simp
            rw [e, card_sdiff_add_card_eq_card hsub]
          omega
        obtain ⟨z, hzDM⟩ := card_eq_one.1 hDM1_1
        have hzD : z ∈ D := (mem_sdiff.1 (hzDM ▸ mem_singleton_self z)).1
        have hzM1 : z ∉ M1 := (mem_sdiff.1 (hzDM ▸ mem_singleton_self z)).2
        by_cases hM1le3 : M1.card ≤ 3
        · obtain ⟨M2, hM2, hzM2, hdisj⟩ :=
            exists_disjoint_out_of_card_le3 (F := F) (L := L) g (ho z hzD) hzM1 hM1le3
          refine ⟨{M1, M2}, ?_, match_two hdisj.symm, ?_⟩
          · intro N hN
            rcases mem_insert.1 hN with rfl | hN
            · exact hM1
            · rw [mem_singleton.1 hN]; exact hM2
          · intro x hx
            by_cases hxM : x ∈ M1
            · exact ⟨M1, mem_insert_self _ _, hxM⟩
            · have hxz : x = z := mem_singleton.1 (hzDM ▸ mem_sdiff.2 ⟨hx, hxM⟩)
              rw [hxz]; exact ⟨M2, mem_insert_of_mem (mem_singleton_self _), hzM2⟩
        · have hint2 : (M1 ∩ D).card = 2 := by
            have hsub : M1 ∩ D ⊆ D := inter_subset_right
            have hsp : (D \ M1).card + (M1 ∩ D).card = D.card := by
              have e : D \ M1 = D \ (M1 ∩ D) := by ext w; simp
              rw [e, card_sdiff_add_card_eq_card hsub]
            omega
          obtain ⟨u, v, huv, hM1uv⟩ := card_eq_two.1 hint2
          have huM : u ∈ M1 := (mem_inter.1 (hM1uv ▸ mem_insert_self u {v})).1
          have huD : u ∈ D := (mem_inter.1 (hM1uv ▸ mem_insert_self u {v})).2
          have hvM : v ∈ M1 := (mem_inter.1 (hM1uv ▸ mem_insert_of_mem (mem_singleton_self v))).1
          have hvD : v ∈ D := (mem_inter.1 (hM1uv ▸ mem_insert_of_mem (mem_singleton_self v))).2
          have hM1_4 : M1.card = 4 := by
            have := out_card_le_four_of_o4 g h6 (hD_notL u huD) (ho u huD) hM1 huM
            omega
          have hM1sub : M1 ⊆ univ \ L := fun q hq =>
            mem_sdiff.2 ⟨mem_univ _, disjoint_left.1 (mem_filter.1 hM1).2 hq⟩
          have hrem3 : ((univ \ L) \ M1).card = 3 := by
            rw [card_sdiff_of_subset hM1sub, card_outside_seven h6, hM1_4]
          have hz_in : z ∈ (univ \ L) \ M1 := mem_sdiff.2 ⟨hDX hzD, hzM1⟩
          have her2 : (((univ \ L) \ M1).erase z).card = 2 := by
            rw [card_erase_of_mem hz_in, hrem3]
          obtain ⟨w, hw⟩ := card_pos.1 (by omega : 0 < (((univ \ L) \ M1).erase z).card)
          have hwz : w ≠ z := ne_of_mem_erase hw
          have hwX := mem_of_mem_erase hw
          have hwL : w ∉ L := (mem_sdiff.1 (mem_sdiff.1 hwX).1).2
          have hwM1 : w ∉ M1 := (mem_sdiff.1 hwX).2
          have huz : ({u, z} : Line) ∈ Out F L :=
            out_pair_of_card4 g h6 (hD_notL u huD) (ho u huD) hM1 huM hM1_4 (hD_notL z hzD) hzM1
          have hvw : ({v, w} : Line) ∈ Out F L :=
            out_pair_of_card4 g h6 (hD_notL v hvD) (ho v hvD) hM1 hvM hM1_4 hwL hwM1
          have hdisj : Disjoint ({u, z} : Line) {v, w} :=
            disj_pair huv (fun e => hwM1 (e ▸ huM)) (fun e => hzM1 (e ▸ hvM)) hwz.symm
          refine ⟨{{u, z}, {v, w}}, ?_, match_two hdisj, ?_⟩
          · intro N hN
            rcases mem_insert.1 hN with rfl | hN
            · exact huz
            · rw [mem_singleton.1 hN]; exact hvw
          · intro x hx
            by_cases hxM : x ∈ M1
            · have hxuv : x ∈ ({u, v} : Finset P) := hM1uv ▸ mem_inter.2 ⟨hxM, hx⟩
              rcases mem_insert.1 hxuv with hxu | hxuv
              · rw [hxu]; exact ⟨{u, z}, mem_insert_self _ _, mem_insert_self _ _⟩
              · rw [mem_singleton.1 hxuv]
                exact ⟨{v, w}, mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _⟩
            · have hxz : x = z := mem_singleton.1 (hzDM ▸ mem_sdiff.2 ⟨hx, hxM⟩)
              rw [hxz]
              exact ⟨{u, z}, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
    · -- Geen buitenlijn raakt ≥ 2 punten van D: alle paren tussen D en (univ \ L) \ D liggen in Out.
      push Not at hhit
      have hR4 : ((univ \ L) \ D).card = 4 := by
        rw [card_sdiff_of_subset hDX, card_outside_seven h6, h3]
      have hall_pairs : ∀ x ∈ D, ∀ y ∈ (univ \ L) \ D, ({x, y} : Line) ∈ Out F L := by
        intro x hxD
        apply out_pairs_of_subset_insert g (Subset.refl _) (fun h => (mem_sdiff.1 h).2 hxD)
        · intro N hNt z hz
          have hzN := mem_of_mem_erase hz
          have hzx := ne_of_mem_erase hz
          have hN := (mem_thru.1 hNt).1
          have hxN := (mem_thru.1 hNt).2
          refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _,
            disjoint_left.1 (mem_filter.1 hN).2 hzN⟩, fun hzD => ?_⟩
          have hsub2 : ({x, z} : Finset P) ⊆ N ∩ D := by
            intro q hq
            rcases mem_insert.1 hq with rfl | hq
            · exact mem_inter.2 ⟨hxN, hxD⟩
            · rw [mem_singleton.1 hq]; exact mem_inter.2 ⟨hzN, hzD⟩
          have hc2 := card_le_card hsub2
          rw [card_pair hzx.symm] at hc2
          have := hhit N hN
          omega
        · rw [hR4]; exact ho x hxD
      obtain ⟨x1, hx1D⟩ := card_pos.1 (by omega : 0 < D.card)
      obtain ⟨x2, x3, hx23, hDer⟩ := card_eq_two.1 (by rw [card_erase_of_mem hx1D, h3] : (D.erase x1).card = 2)
      have hx2D : x2 ∈ D := mem_of_mem_erase (hDer ▸ mem_insert_self x2 {x3})
      have hx3D : x3 ∈ D := mem_of_mem_erase (hDer ▸ mem_insert_of_mem (mem_singleton_self x3))
      have hx12 : x1 ≠ x2 := (ne_of_mem_erase (hDer ▸ mem_insert_self x2 {x3})).symm
      have hx13 : x1 ≠ x3 := (ne_of_mem_erase (hDer ▸ mem_insert_of_mem (mem_singleton_self x3))).symm
      set R := (univ \ L) \ D
      obtain ⟨y1, hy1R⟩ := card_pos.1 (by omega : 0 < R.card)
      obtain ⟨y2, hy2e⟩ := card_pos.1 (by rw [card_erase_of_mem hy1R, hR4]; omega : 0 < (R.erase y1).card)
      have hy2R : y2 ∈ R := mem_of_mem_erase hy2e
      have hy12 : y1 ≠ y2 := (ne_of_mem_erase hy2e).symm
      obtain ⟨y3, hy3e⟩ := card_pos.1
        (by rw [card_erase_of_mem hy2e, card_erase_of_mem hy1R, hR4]; omega :
          0 < ((R.erase y1).erase y2).card)
      have hy3R : y3 ∈ R := mem_of_mem_erase (mem_of_mem_erase hy3e)
      have hy23 : y2 ≠ y3 := (ne_of_mem_erase hy3e).symm
      have hy13 : y1 ≠ y3 := (ne_of_mem_erase (mem_of_mem_erase hy3e)).symm
      have hDR_ne : ∀ x ∈ D, ∀ y ∈ R, x ≠ y := fun x hx y hy e => (mem_sdiff.1 hy).2 (e ▸ hx)
      have d12 : Disjoint ({x1, y1} : Line) {x2, y2} :=
        disj_pair hx12 (hDR_ne x1 hx1D y2 hy2R) (hDR_ne x2 hx2D y1 hy1R).symm hy12
      have d13 : Disjoint ({x1, y1} : Line) {x3, y3} :=
        disj_pair hx13 (hDR_ne x1 hx1D y3 hy3R) (hDR_ne x3 hx3D y1 hy1R).symm hy13
      have d23 : Disjoint ({x2, y2} : Line) {x3, y3} :=
        disj_pair hx23 (hDR_ne x2 hx2D y3 hy3R) (hDR_ne x3 hx3D y2 hy2R).symm hy23
      refine ⟨{{x1, y1}, {x2, y2}, {x3, y3}}, ?_, match_three d12 d13 d23, ?_⟩
      · intro N hN
        simp only [mem_insert, mem_singleton] at hN
        rcases hN with rfl | rfl | rfl
        · exact hall_pairs x1 hx1D y1 hy1R
        · exact hall_pairs x2 hx2D y2 hy2R
        · exact hall_pairs x3 hx3D y3 hy3R
      · intro x hx
        by_cases e1 : x = x1
        · rw [e1]; exact ⟨{x1, y1}, mem_insert_self _ _, mem_insert_self _ _⟩
        · have hx23' : x ∈ ({x2, x3} : Finset P) := hDer ▸ mem_erase.2 ⟨e1, hx⟩
          rcases mem_insert.1 hx23' with hx2 | hx23'
          · rw [hx2]; exact ⟨{x2, y2}, mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩
          · rw [mem_singleton.1 hx23']
            exact ⟨{x3, y3}, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
              mem_insert_self _ _⟩
  -- Geval |D| = 4
  · by_cases hhit3 : ∃ M ∈ Out F L, 3 ≤ (M ∩ D).card
    · obtain ⟨M1, hM1, h3int⟩ := hhit3
      by_cases hcov : D ⊆ M1
      · exact ⟨{M1}, singleton_subset_iff.2 hM1, by simp [IsMatch],
          fun z hz => ⟨M1, mem_singleton_self _, hcov hz⟩⟩
      · have hsub : M1 ∩ D ⊆ D := inter_subset_right
        have hlt : (M1 ∩ D).card < D.card := by
          apply card_lt_card
          exact ⟨hsub, fun h => hcov (fun z hz => (mem_inter.1 (h hz)).1)⟩
        have hint3 : (M1 ∩ D).card = 3 := by omega
        have hDM1_1 : (D \ M1).card = 1 := by
          have e : D \ M1 = D \ (M1 ∩ D) := by ext w; simp
          rw [e, card_sdiff_of_subset hsub, h4, hint3]
        obtain ⟨z, hzDM⟩ := card_eq_one.1 hDM1_1
        have hzD : z ∈ D := (mem_sdiff.1 (hzDM ▸ mem_singleton_self z)).1
        have hzM1 : z ∉ M1 := (mem_sdiff.1 (hzDM ▸ mem_singleton_self z)).2
        by_cases hM1le3 : M1.card ≤ 3
        · obtain ⟨M2, hM2, hzM2, hdisj⟩ :=
            exists_disjoint_out_of_card_le3 (F := F) (L := L) g (ho z hzD) hzM1 hM1le3
          refine ⟨{M1, M2}, ?_, match_two hdisj.symm, ?_⟩
          · intro N hN
            rcases mem_insert.1 hN with rfl | hN
            · exact hM1
            · rw [mem_singleton.1 hN]; exact hM2
          · intro x hx
            by_cases hxM : x ∈ M1
            · exact ⟨M1, mem_insert_self _ _, hxM⟩
            · have hxz : x = z := mem_singleton.1 (hzDM ▸ mem_sdiff.2 ⟨hx, hxM⟩)
              rw [hxz]; exact ⟨M2, mem_insert_of_mem (mem_singleton_self _), hzM2⟩
        · obtain ⟨u, huI⟩ := card_pos.1 (by omega : 0 < (M1 ∩ D).card)
          have huM : u ∈ M1 := (mem_inter.1 huI).1
          have huD : u ∈ D := (mem_inter.1 huI).2
          have hM1_4 : M1.card = 4 := by
            have := out_card_le_four_of_o4 g h6 (hD_notL u huD) (ho u huD) hM1 huM
            omega
          obtain ⟨v, w, hvw, hIer⟩ := card_eq_two.1
            (by rw [card_erase_of_mem huI, hint3] : ((M1 ∩ D).erase u).card = 2)
          have hvI : v ∈ M1 ∩ D := mem_of_mem_erase (hIer ▸ mem_insert_self v {w})
          have hwI : w ∈ M1 ∩ D := mem_of_mem_erase (hIer ▸ mem_insert_of_mem (mem_singleton_self w))
          have huv : u ≠ v := (ne_of_mem_erase (hIer ▸ mem_insert_self v {w})).symm
          have huw : u ≠ w := (ne_of_mem_erase (hIer ▸ mem_insert_of_mem (mem_singleton_self w))).symm
          have hvM : v ∈ M1 := (mem_inter.1 hvI).1
          have hvD : v ∈ D := (mem_inter.1 hvI).2
          have hwM : w ∈ M1 := (mem_inter.1 hwI).1
          have hwD : w ∈ D := (mem_inter.1 hwI).2
          have hM1sub : M1 ⊆ univ \ L := fun q hq =>
            mem_sdiff.2 ⟨mem_univ _, disjoint_left.1 (mem_filter.1 hM1).2 hq⟩
          have hrem3 : ((univ \ L) \ M1).card = 3 := by
            rw [card_sdiff_of_subset hM1sub, card_outside_seven h6, hM1_4]
          have hz_in : z ∈ (univ \ L) \ M1 := mem_sdiff.2 ⟨hDX hzD, hzM1⟩
          obtain ⟨y1, y2, hy12, hRer⟩ := card_eq_two.1
            (by rw [card_erase_of_mem hz_in, hrem3] : (((univ \ L) \ M1).erase z).card = 2)
          have hy1in : y1 ∈ (univ \ L) \ M1 := mem_of_mem_erase (hRer ▸ mem_insert_self y1 {y2})
          have hy2in : y2 ∈ (univ \ L) \ M1 :=
            mem_of_mem_erase (hRer ▸ mem_insert_of_mem (mem_singleton_self y2))
          have hzy1 : z ≠ y1 := (ne_of_mem_erase (hRer ▸ mem_insert_self y1 {y2})).symm
          have hzy2 : z ≠ y2 := (ne_of_mem_erase (hRer ▸ mem_insert_of_mem (mem_singleton_self y2))).symm
          have hy1L : y1 ∉ L := (mem_sdiff.1 (mem_sdiff.1 hy1in).1).2
          have hy1M : y1 ∉ M1 := (mem_sdiff.1 hy1in).2
          have hy2L : y2 ∉ L := (mem_sdiff.1 (mem_sdiff.1 hy2in).1).2
          have hy2M : y2 ∉ M1 := (mem_sdiff.1 hy2in).2
          have huz : ({u, z} : Line) ∈ Out F L :=
            out_pair_of_card4 g h6 (hD_notL u huD) (ho u huD) hM1 huM hM1_4 (hD_notL z hzD) hzM1
          have hvy1 : ({v, y1} : Line) ∈ Out F L :=
            out_pair_of_card4 g h6 (hD_notL v hvD) (ho v hvD) hM1 hvM hM1_4 hy1L hy1M
          have hwy2 : ({w, y2} : Line) ∈ Out F L :=
            out_pair_of_card4 g h6 (hD_notL w hwD) (ho w hwD) hM1 hwM hM1_4 hy2L hy2M
          have d12 : Disjoint ({u, z} : Line) {v, y1} :=
            disj_pair huv (fun e => hy1M (e ▸ huM)) (fun e => hzM1 (e ▸ hvM)) hzy1
          have d13 : Disjoint ({u, z} : Line) {w, y2} :=
            disj_pair huw (fun e => hy2M (e ▸ huM)) (fun e => hzM1 (e ▸ hwM)) hzy2
          have d23 : Disjoint ({v, y1} : Line) {w, y2} :=
            disj_pair hvw (fun e => hy2M (e ▸ hvM)) (fun e => hy1M (e ▸ hwM)) hy12
          refine ⟨{{u, z}, {v, y1}, {w, y2}}, ?_, match_three d12 d13 d23, ?_⟩
          · intro N hN
            simp only [mem_insert, mem_singleton] at hN
            rcases hN with rfl | rfl | rfl
            · exact huz
            · exact hvy1
            · exact hwy2
          · intro x hx
            by_cases hxM : x ∈ M1
            · have hxI : x ∈ M1 ∩ D := mem_inter.2 ⟨hxM, hx⟩
              by_cases eu : x = u
              · rw [eu]; exact ⟨{u, z}, mem_insert_self _ _, mem_insert_self _ _⟩
              · have hxvw : x ∈ ({v, w} : Finset P) := hIer ▸ mem_erase.2 ⟨eu, hxI⟩
                rcases mem_insert.1 hxvw with hxv | hxvw
                · rw [hxv]; exact ⟨{v, y1}, mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩
                · rw [mem_singleton.1 hxvw]
                  exact ⟨{w, y2}, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
                    mem_insert_self _ _⟩
            · have hxz : x = z := mem_singleton.1 (hzDM ▸ mem_sdiff.2 ⟨hx, hxM⟩)
              rw [hxz]; exact ⟨{u, z}, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
    · -- Geen buitenlijn raakt ≥ 3 punten van D.
      push Not at hhit3
      by_cases hex2 : ∃ M ∈ Out F L, M.card = 2 ∧ M ⊆ D
      · obtain ⟨M1, hM1, hM1_2, hM1_sub⟩ := hex2
        exact cover_four_of_out2 g h6 hDX h4 ho hM1 hM1_2 hM1_sub
      · push Not at hex2
        by_cases hex4 : ∃ M ∈ Out F L, (M ∩ D).card = 2 ∧ M.card = 4
        · obtain ⟨M1, hM1, hint2, hM1_4⟩ := hex4
          obtain ⟨u, v, huv, hM1uv⟩ := card_eq_two.1 hint2
          have huM : u ∈ M1 := (mem_inter.1 (hM1uv ▸ mem_insert_self u {v})).1
          have huD : u ∈ D := (mem_inter.1 (hM1uv ▸ mem_insert_self u {v})).2
          have hvM : v ∈ M1 := (mem_inter.1 (hM1uv ▸ mem_insert_of_mem (mem_singleton_self v))).1
          have hvD : v ∈ D := (mem_inter.1 (hM1uv ▸ mem_insert_of_mem (mem_singleton_self v))).2
          have hDM2 : (D \ M1).card = 2 := by
            have e : D \ M1 = D \ (M1 ∩ D) := by ext w; simp
            rw [e, card_sdiff_of_subset inter_subset_right, h4, hint2]
          obtain ⟨a, b, hab, hDMab⟩ := card_eq_two.1 hDM2
          have haD : a ∈ D := (mem_sdiff.1 (hDMab ▸ mem_insert_self a {b})).1
          have haM : a ∉ M1 := (mem_sdiff.1 (hDMab ▸ mem_insert_self a {b})).2
          have hbD : b ∈ D := (mem_sdiff.1 (hDMab ▸ mem_insert_of_mem (mem_singleton_self b))).1
          have hbM : b ∉ M1 := (mem_sdiff.1 (hDMab ▸ mem_insert_of_mem (mem_singleton_self b))).2
          have hua : ({u, a} : Line) ∈ Out F L :=
            out_pair_of_card4 g h6 (hD_notL u huD) (ho u huD) hM1 huM hM1_4 (hD_notL a haD) haM
          have hvb : ({v, b} : Line) ∈ Out F L :=
            out_pair_of_card4 g h6 (hD_notL v hvD) (ho v hvD) hM1 hvM hM1_4 (hD_notL b hbD) hbM
          have hdisj : Disjoint ({u, a} : Line) {v, b} :=
            disj_pair huv (fun e => hbM (e ▸ huM)) (fun e => haM (e ▸ hvM)) hab
          refine ⟨{{u, a}, {v, b}}, ?_, match_two hdisj, ?_⟩
          · intro N hN
            rcases mem_insert.1 hN with rfl | hN
            · exact hua
            · rw [mem_singleton.1 hN]; exact hvb
          · intro x hx
            by_cases hxM : x ∈ M1
            · have hxuv : x ∈ ({u, v} : Finset P) := hM1uv ▸ mem_inter.2 ⟨hxM, hx⟩
              rcases mem_insert.1 hxuv with hxu | hxuv
              · rw [hxu]; exact ⟨{u, a}, mem_insert_self _ _, mem_insert_self _ _⟩
              · rw [mem_singleton.1 hxuv]
                exact ⟨{v, b}, mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _⟩
            · have hxab : x ∈ ({a, b} : Finset P) := hDMab ▸ mem_sdiff.2 ⟨hx, hxM⟩
              rcases mem_insert.1 hxab with hxa | hxab
              · rw [hxa]; exact ⟨{u, a}, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
              · rw [mem_singleton.1 hxab]
                exact ⟨{v, b}, mem_insert_of_mem (mem_singleton_self _),
                  mem_insert_of_mem (mem_singleton_self _)⟩
        · push Not at hex4
          -- Er moet een buitenlijn met (M ∩ D).card = 2 bestaan (anders o(x) ≤ |(X \ D)| = 3 < 4).
          have hex3 : ∃ M ∈ Out F L, (M ∩ D).card = 2 := by
            by_contra hnone
            push Not at hnone
            obtain ⟨x0, hx0D⟩ := card_pos.1 (by omega : 0 < D.card)
            set T := thru (Out F L) x0
            have hR3 : ((univ \ L) \ D).card = 3 := by
              rw [card_sdiff_of_subset hDX, card_outside_seven h6, h4]
            have hbi : T.biUnion (fun N => N.erase x0) ⊆ (univ \ L) \ D := by
              intro z hz
              obtain ⟨N, hNt, hzN⟩ := mem_biUnion.1 hz
              have hN := (mem_thru.1 hNt).1
              have hx0N := (mem_thru.1 hNt).2
              refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _,
                disjoint_left.1 (mem_filter.1 hN).2 (mem_of_mem_erase hzN)⟩, fun hzD => ?_⟩
              have hsub2 : ({x0, z} : Finset P) ⊆ N ∩ D := by
                intro q hq
                rcases mem_insert.1 hq with rfl | hq
                · exact mem_inter.2 ⟨hx0N, hx0D⟩
                · rw [mem_singleton.1 hq]; exact mem_inter.2 ⟨mem_of_mem_erase hzN, hzD⟩
              have hc2 := card_le_card hsub2
              rw [card_pair (ne_of_mem_erase hzN).symm] at hc2
              have hlt3 := hhit3 N hN
              have hne2 := hnone N hN
              omega
            have hpd : (T : Set Line).PairwiseDisjoint (fun N => N.erase x0) := by
              intro A hA B hB ne
              rw [Function.onFun, disjoint_left]
              intro z zA zB
              exact ne (g.eq (mem_filter.1 (mem_thru.1 hA).1).1 (mem_filter.1 (mem_thru.1 hB).1).1
                (ne_of_mem_erase zA).symm (mem_thru.1 hA).2 (mem_of_mem_erase zA)
                (mem_thru.1 hB).2 (mem_of_mem_erase zB))
            have hsum : ∑ N ∈ T, (N.erase x0).card ≤ 3 := by
              have := card_le_card hbi
              rwa [card_biUnion hpd, hR3] at this
            have hlow : T.card * 1 ≤ ∑ N ∈ T, (N.erase x0).card := by
              refine card_nsmul_le_sum T _ 1 (fun N hN => ?_)
              have hsz := g.size N (mem_filter.1 (mem_thru.1 hN).1).1
              rw [card_erase_of_mem (mem_thru.1 hN).2]
              omega
            have hox0 : 4 ≤ T.card := ho x0 hx0D
            omega
          obtain ⟨M1, hM1, hint2⟩ := hex3
          obtain ⟨u, v, huv, hM1uv⟩ := card_eq_two.1 hint2
          have huM : u ∈ M1 := (mem_inter.1 (hM1uv ▸ mem_insert_self u {v})).1
          have huD : u ∈ D := (mem_inter.1 (hM1uv ▸ mem_insert_self u {v})).2
          have hvM : v ∈ M1 := (mem_inter.1 (hM1uv ▸ mem_insert_of_mem (mem_singleton_self v))).1
          have hvD : v ∈ D := (mem_inter.1 (hM1uv ▸ mem_insert_of_mem (mem_singleton_self v))).2
          have hM1_3 : M1.card = 3 := by
            have hle4 := out_card_le_four_of_o4 g h6 (hD_notL u huD) (ho u huD) hM1 huM
            have hne4 := hex4 M1 hM1 hint2
            have hge2 : 2 ≤ M1.card := by
              have := card_le_card (inter_subset_left : M1 ∩ D ⊆ M1); omega
            have hne2 : M1.card ≠ 2 := fun h2' => by
              have hsubD : M1 ⊆ D := by
                have heq : M1 ∩ D = M1 := eq_of_subset_of_card_le inter_subset_left (by omega)
                rw [← heq]; exact inter_subset_right
              exact hex2 M1 hM1 h2' hsubD
            omega
          have hDM2 : (D \ M1).card = 2 := by
            have e : D \ M1 = D \ (M1 ∩ D) := by ext w; simp
            rw [e, card_sdiff_of_subset inter_subset_right, h4, hint2]
          obtain ⟨a, b, hab, hDMab⟩ := card_eq_two.1 hDM2
          have haD : a ∈ D := (mem_sdiff.1 (hDMab ▸ mem_insert_self a {b})).1
          have haM : a ∉ M1 := (mem_sdiff.1 (hDMab ▸ mem_insert_self a {b})).2
          have hbD : b ∈ D := (mem_sdiff.1 (hDMab ▸ mem_insert_of_mem (mem_singleton_self b))).1
          have hbM : b ∉ M1 := (mem_sdiff.1 (hDMab ▸ mem_insert_of_mem (mem_singleton_self b))).2
          by_cases hjoin : ∃ M2 ∈ Out F L, Disjoint M2 M1 ∧ a ∈ M2 ∧ b ∈ M2
          · obtain ⟨M2, hM2, hdisj, haM2, hbM2⟩ := hjoin
            refine ⟨{M1, M2}, ?_, match_two hdisj.symm, ?_⟩
            · intro N hN
              rcases mem_insert.1 hN with rfl | hN
              · exact hM1
              · rw [mem_singleton.1 hN]; exact hM2
            · intro x hx
              by_cases hxM : x ∈ M1
              · exact ⟨M1, mem_insert_self _ _, hxM⟩
              · have hxab : x ∈ ({a, b} : Finset P) := hDMab ▸ mem_sdiff.2 ⟨hx, hxM⟩
                rcases mem_insert.1 hxab with rfl | hxab
                · exact ⟨M2, mem_insert_of_mem (mem_singleton_self _), haM2⟩
                · rw [mem_singleton.1 hxab]
                  exact ⟨M2, mem_insert_of_mem (mem_singleton_self _), hbM2⟩
          · push Not at hjoin
            -- Stel R2 = (univ \ L) \ (M1 ∪ D); dit heeft grootte 2.
            set R2 := (univ \ L) \ (M1 ∪ D)
            have hM1sub : M1 ⊆ univ \ L := fun q hq =>
              mem_sdiff.2 ⟨mem_univ _, disjoint_left.1 (mem_filter.1 hM1).2 hq⟩
            have hR2_2 : R2.card = 2 := by
              have hu5 : (M1 ∪ D).card = 5 := by
                have := card_union_add_card_inter M1 D
                omega
              rw [card_sdiff_of_subset (union_subset hM1sub hDX), card_outside_seven h6, hu5]
            -- Hulplemma: elk punt c ∈ {a, b} heeft minstens 2 buitenlijnen disjunct van M1.
            have hge2_disj : ∀ c ∈ ({a, b} : Finset P),
                2 ≤ ((thru (Out F L) c).filter (fun N => Disjoint N M1)).card := by
              intro c hc
              have hcD : c ∈ D := by
                rcases mem_insert.1 hc with rfl | hc
                · exact haD
                · rw [mem_singleton.1 hc]; exact hbD
              have hcM : c ∉ M1 := by
                rcases mem_insert.1 hc with rfl | hc
                · exact haM
                · rw [mem_singleton.1 hc]; exact hbM
              have hc_other : ∀ N ∈ thru (Out F L) c, Disjoint N M1 →
                  (N.erase c) ⊆ R2 := by
                intro N hNt hdisj z hz
                have hzN := mem_of_mem_erase hz
                have hzc := ne_of_mem_erase hz
                have hN := (mem_thru.1 hNt).1
                have hzL : z ∉ L := disjoint_left.1 (mem_filter.1 hN).2 hzN
                have hzM : z ∉ M1 := disjoint_left.1 hdisj hzN
                refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, hzL⟩, fun hzU => ?_⟩
                rcases mem_union.1 hzU with hzM' | hzD
                · exact hzM hzM'
                · have hzab : z ∈ ({a, b} : Finset P) := hDMab ▸ mem_sdiff.2 ⟨hzD, hzM⟩
                  rcases mem_insert.1 hc with rfl | hc'
                  · rcases mem_insert.1 hzab with rfl | hzab'
                    · exact hzc rfl
                    · rw [mem_singleton.1 hzab'] at hzN
                      exact hjoin N hN hdisj (mem_thru.1 hNt).2 hzN
                  · rw [mem_singleton.1 hc'] at hNt hzc
                    rcases mem_insert.1 hzab with rfl | hzab'
                    · exact hjoin N hN hdisj hzN (mem_thru.1 hNt).2
                    · exact hzc (mem_singleton.1 hzab')
              by_contra hlt2
              set Tmeet := (thru (Out F L) c).filter (fun N => ¬ Disjoint N M1)
              set Tdisj := (thru (Out F L) c).filter (fun N => Disjoint N M1)
              have hsp : Tdisj.card + Tmeet.card = (thru (Out F L) c).card :=
                card_filter_add_card_filter_not (s := thru (Out F L) c) (fun N => Disjoint N M1)
              have hm3 : Tmeet.card ≤ M1.card := out_meet_card_le (F := F) (L := L) g hcM
              have hlt2' : Tdisj.card < 2 := by simpa [Tdisj] using hlt2
              have hoc : 4 ≤ (thru (Out F L) c).card := ho c hcD
              have hTmeet3 : Tmeet.card = 3 := by omega
              have hTdisj1 : Tdisj.card = 1 := by omega
              -- Elke p ∈ M1 moet getroffen worden door een lijn van Tmeet (want Tmeet.card = 3 = M1.card).
              have hhit_all : ∀ p ∈ M1, ∃ N ∈ Tmeet, p ∈ N := by
                have hinj : ∀ p ∈ M1, (Tmeet.filter (fun N => p ∈ N)).card ≤ 1 := by
                  intro p hp
                  rw [card_le_one]
                  intro A hA B hB
                  have hpc : p ≠ c := fun e => hcM (e ▸ hp)
                  have hAt := (mem_filter.1 (mem_filter.1 hA).1).1
                  have hBt := (mem_filter.1 (mem_filter.1 hB).1).1
                  exact g.eq (mem_filter.1 (mem_thru.1 hAt).1).1 (mem_filter.1 (mem_thru.1 hBt).1).1
                    hpc.symm (mem_thru.1 hAt).2 (mem_filter.1 hA).2
                    (mem_thru.1 hBt).2 (mem_filter.1 hB).2
                have hcov_tm : Tmeet ⊆ M1.biUnion (fun p => Tmeet.filter (fun N => p ∈ N)) := by
                  intro N hN
                  obtain ⟨p, hpN, hpM⟩ := not_disjoint_iff.1 (mem_filter.1 hN).2
                  exact mem_biUnion.2 ⟨p, hpM, mem_filter.2 ⟨hN, hpN⟩⟩
                intro p hp
                by_contra hno
                push Not at hno
                have h0 : (Tmeet.filter (fun N => p ∈ N)).card = 0 := by
                  rw [card_eq_zero, eq_empty_iff_forall_notMem]
                  intro N hN; exact hno N (mem_filter.1 hN).1 (mem_filter.1 hN).2
                have hbi := (card_le_card hcov_tm).trans card_biUnion_le
                rw [← add_sum_erase _ _ hp, h0, zero_add] at hbi
                have hrest := sum_le_card_nsmul (M1.erase p)
                  (fun q => (Tmeet.filter (fun N => q ∈ N)).card) 1
                  (fun q hq => hinj q (mem_of_mem_erase hq))
                rw [card_erase_of_mem hp, hM1_3] at hrest
                have hrest' : ∑ q ∈ M1.erase p, (Tmeet.filter (fun N => q ∈ N)).card ≤ 2 := by
                  simpa using hrest
                omega
              obtain ⟨Lu, hLuTm, huLu⟩ := hhit_all u huM
              obtain ⟨Lv, hLvTm, hvLv⟩ := hhit_all v hvM
              have hLuOut : Lu ∈ Out F L := (mem_thru.1 (mem_filter.1 hLuTm).1).1
              have hcLu : c ∈ Lu := (mem_thru.1 (mem_filter.1 hLuTm).1).2
              have hLvOut : Lv ∈ Out F L := (mem_thru.1 (mem_filter.1 hLvTm).1).1
              have hcLv : c ∈ Lv := (mem_thru.1 (mem_filter.1 hLvTm).1).2
              -- Zowel Lu als Lv raakt D in c en u (resp. v), dus |Lu| = |Lv| = 3 en hun 3e punt ligt in R2.
              have hthird : ∀ {N : Line} {w : P}, N ∈ Out F L → c ∈ N → w ∈ N → w ∈ M1 → w ∈ D →
                  ∃ z ∈ R2, z ∈ N := by
                intro N w hN hcN hwN hwM hwD
                have hcw : c ≠ w := fun e => hcM (e ▸ hwM)
                have hsub2 : ({c, w} : Finset P) ⊆ N ∩ D := by
                  intro q hq
                  rcases mem_insert.1 hq with rfl | hq
                  · exact mem_inter.2 ⟨hcN, hcD⟩
                  · rw [mem_singleton.1 hq]; exact mem_inter.2 ⟨hwN, hwD⟩
                have hintN : (N ∩ D).card = 2 := by
                  have hge := card_le_card hsub2
                  rw [card_pair hcw] at hge
                  have hlt := hhit3 N hN
                  omega
                have hN3 : N.card = 3 := by
                  have hle4 := out_card_le_four_of_o4 g h6 (hD_notL c hcD) (ho c hcD) hN hcN
                  have hne4 := hex4 N hN hintN
                  have hge2 : 2 ≤ N.card := by
                    have := card_le_card (inter_subset_left : N ∩ D ⊆ N); omega
                  have hne2 : N.card ≠ 2 := fun h2' => by
                    have hND : N ⊆ D := by
                      have heq := eq_of_subset_of_card_le (inter_subset_left : N ∩ D ⊆ N) (by omega)
                      rw [← heq]; exact inter_subset_right
                    exact hex2 N hN h2' hND
                  omega
                have hsubN : ({c, w} : Finset P) ⊆ N := fun q hq => by
                  rcases mem_insert.1 hq with rfl | hq
                  · exact hcN
                  · rw [mem_singleton.1 hq]; exact hwN
                have hrem1 : (N \ {c, w}).card = 1 := by
                  rw [card_sdiff_of_subset hsubN, hN3, card_pair hcw]
                obtain ⟨z, hz⟩ := card_eq_one.1 hrem1
                have hz_in : z ∈ N \ {c, w} := hz ▸ mem_singleton_self z
                have hzN : z ∈ N := (mem_sdiff.1 hz_in).1
                have hzcw : z ∉ ({c, w} : Finset P) := (mem_sdiff.1 hz_in).2
                have hzL : z ∉ L := disjoint_left.1 (mem_filter.1 hN).2 hzN
                refine ⟨z, mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, hzL⟩, fun hzU => ?_⟩, hzN⟩
                rcases mem_union.1 hzU with hzM | hzD
                · have hzw : z ≠ w := fun e => hzcw (e ▸ mem_insert_of_mem (mem_singleton_self _))
                  have hNM1 : N = M1 := g.eq (mem_filter.1 hN).1 (mem_filter.1 hM1).1 hzw hzN hwN hzM hwM
                  exact hcM (hNM1 ▸ hcN)
                · have hsub3 : insert z ({c, w} : Finset P) ⊆ N ∩ D := by
                    intro q hq
                    rcases mem_insert.1 hq with rfl | hq
                    · exact mem_inter.2 ⟨hzN, hzD⟩
                    · exact hsub2 hq
                  have hc3 := card_le_card hsub3
                  rw [card_insert_of_notMem hzcw, card_pair hcw] at hc3
                  omega
              obtain ⟨zu, hzuR, hzuLu⟩ := hthird hLuOut hcLu huLu huM huD
              obtain ⟨zv, hzvR, hzvLv⟩ := hthird hLvOut hcLv hvLv hvM hvD
              have hLuLv : Lu ≠ Lv := fun e => by
                rw [← e] at hvLv
                have hEq := g.eq (mem_filter.1 hLuOut).1 (mem_filter.1 hM1).1 huv huLu hvLv huM hvM
                exact hcM (hEq ▸ hcLu)
              have hzuzv : zu ≠ zv := fun e => by
                have hczu : c ≠ zu := fun e' => (mem_sdiff.1 hzuR).2 (mem_union_right _ (e' ▸ hcD))
                exact hLuLv (g.eq (mem_filter.1 hLuOut).1 (mem_filter.1 hLvOut).1 hczu
                  hcLu hzuLu hcLv (e ▸ hzvLv))
              -- Nu moet de lijn L0 ∈ Tdisj ook een punt in R2 = {zu, zv} hebben, in strijd met lineariteit bij c!
              obtain ⟨L0, hL0⟩ := card_pos.1 (by omega : 0 < Tdisj.card)
              have hL0t := (mem_filter.1 hL0).1
              have hL0d := (mem_filter.1 hL0).2
              have hL0sz := g.size L0 (mem_filter.1 (mem_thru.1 hL0t).1).1
              obtain ⟨z0, hz0e⟩ := card_pos.1
                (by rw [card_erase_of_mem (mem_thru.1 hL0t).2]; omega : 0 < (L0.erase c).card)
              have hz0R : z0 ∈ R2 := hc_other L0 hL0t hL0d hz0e
              have hR2eq : R2 = {zu, zv} := (eq_of_subset_of_card_le (by
                intro q hq
                rcases mem_insert.1 hq with rfl | hq
                · exact hzuR
                · rw [mem_singleton.1 hq]; exact hzvR) (by rw [hR2_2, card_pair hzuzv])).symm
              have hz0_in : z0 ∈ ({zu, zv} : Finset P) := hR2eq ▸ hz0R
              have hcz0 : c ≠ z0 := (ne_of_mem_erase hz0e).symm
              rcases mem_insert.1 hz0_in with rfl | hz0_in
              · have hEq := g.eq (mem_filter.1 (mem_thru.1 hL0t).1).1 (mem_filter.1 hLuOut).1 hcz0
                  (mem_thru.1 hL0t).2 (mem_of_mem_erase hz0e) hcLu hzuLu
                exact disjoint_left.1 hL0d (hEq ▸ huLu) huM
              · rw [mem_singleton.1 hz0_in] at hz0e hcz0
                have hEq := g.eq (mem_filter.1 (mem_thru.1 hL0t).1).1 (mem_filter.1 hLvOut).1 hcz0
                  (mem_thru.1 hL0t).2 (mem_of_mem_erase hz0e) hcLv hzvLv
                exact disjoint_left.1 hL0d (hEq ▸ hvLv) hvM
            -- Nu hebben zowel a als b ≥ 2 lijnen disjunct van M1 binnen R2 (grootte 2), dus alle paren met R2!
            obtain ⟨y2, y3, hy23, hR2eq⟩ := card_eq_two.1 hR2_2
            have hy2R : y2 ∈ R2 := hR2eq ▸ mem_insert_self y2 {y3}
            have hy3R : y3 ∈ R2 := hR2eq ▸ mem_insert_of_mem (mem_singleton_self y3)
            have ha_pairs : ∀ y ∈ R2, ({a, y} : Line) ∈ Out F L := by
              apply out_pairs_of_subset_insert g
                (filter_subset (fun N => Disjoint N M1) (thru (Out F L) a))
                (fun h => (mem_sdiff.1 h).2 (mem_union_right _ haD))
              · intro N hN z hz
                obtain ⟨hNt, hdisj⟩ := mem_filter.1 hN
                have hzN := mem_of_mem_erase hz
                have hza := ne_of_mem_erase hz
                have hzL : z ∉ L := disjoint_left.1 (mem_filter.1 (mem_thru.1 hNt).1).2 hzN
                have hzM : z ∉ M1 := disjoint_left.1 hdisj hzN
                refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, hzL⟩, fun hzU => ?_⟩
                rcases mem_union.1 hzU with hzM' | hzD
                · exact hzM hzM'
                · have hzab : z ∈ ({a, b} : Finset P) := hDMab ▸ mem_sdiff.2 ⟨hzD, hzM⟩
                  rcases mem_insert.1 hzab with rfl | hzab'
                  · exact hza rfl
                  · rw [mem_singleton.1 hzab'] at hzN
                    exact hjoin N (mem_thru.1 hNt).1 hdisj (mem_thru.1 hNt).2 hzN
              · rw [hR2_2]; exact hge2_disj a (mem_insert_self _ _)
            have hb_pairs : ∀ y ∈ R2, ({b, y} : Line) ∈ Out F L := by
              apply out_pairs_of_subset_insert g
                (filter_subset (fun N => Disjoint N M1) (thru (Out F L) b))
                (fun h => (mem_sdiff.1 h).2 (mem_union_right _ hbD))
              · intro N hN z hz
                obtain ⟨hNt, hdisj⟩ := mem_filter.1 hN
                have hzN := mem_of_mem_erase hz
                have hzb := ne_of_mem_erase hz
                have hzL : z ∉ L := disjoint_left.1 (mem_filter.1 (mem_thru.1 hNt).1).2 hzN
                have hzM : z ∉ M1 := disjoint_left.1 hdisj hzN
                refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, hzL⟩, fun hzU => ?_⟩
                rcases mem_union.1 hzU with hzM' | hzD
                · exact hzM hzM'
                · have hzab : z ∈ ({a, b} : Finset P) := hDMab ▸ mem_sdiff.2 ⟨hzD, hzM⟩
                  rcases mem_insert.1 hzab with rfl | hzab'
                  · exact hjoin N (mem_thru.1 hNt).1 hdisj hzN (mem_thru.1 hNt).2
                  · exact hzb (mem_singleton.1 hzab')
              · rw [hR2_2]; exact hge2_disj b (mem_insert_of_mem (mem_singleton_self _))
            have hy2M : y2 ∉ M1 := fun h => (mem_sdiff.1 hy2R).2 (mem_union_left _ h)
            have hy3M : y3 ∉ M1 := fun h => (mem_sdiff.1 hy3R).2 (mem_union_left _ h)
            have d12 : Disjoint M1 ({a, y2} : Line) := by
              rw [disjoint_right]; intro q hq
              rcases mem_insert.1 hq with rfl | hq
              · exact haM
              · rw [mem_singleton.1 hq]; exact hy2M
            have d13 : Disjoint M1 ({b, y3} : Line) := by
              rw [disjoint_right]; intro q hq
              rcases mem_insert.1 hq with rfl | hq
              · exact hbM
              · rw [mem_singleton.1 hq]; exact hy3M
            have d23 : Disjoint ({a, y2} : Line) {b, y3} :=
              disj_pair hab (fun e => (mem_sdiff.1 hy3R).2 (mem_union_right _ (e ▸ haD)))
                (fun e : y2 = b => (mem_sdiff.1 hy2R).2 (mem_union_right _ (e.symm ▸ hbD))) hy23
            refine ⟨{M1, {a, y2}, {b, y3}}, ?_, match_three d12 d13 d23, ?_⟩
            · intro N hN
              simp only [mem_insert, mem_singleton] at hN
              rcases hN with rfl | rfl | rfl
              · exact hM1
              · exact ha_pairs y2 hy2R
              · exact hb_pairs y3 hy3R
            · intro x hx
              by_cases hxM : x ∈ M1
              · exact ⟨M1, mem_insert_self _ _, hxM⟩
              · have hxab : x ∈ ({a, b} : Finset P) := hDMab ▸ mem_sdiff.2 ⟨hx, hxM⟩
                rcases mem_insert.1 hxab with hxa | hxab
                · rw [hxa]; exact ⟨{a, y2}, mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩
                · rw [mem_singleton.1 hxab]
                  exact ⟨{b, y3}, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
                    mem_insert_self _ _⟩

end Matching


end EFL13K0Census

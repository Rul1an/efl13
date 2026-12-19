module
public import EFL13.C9.C9Census
@[expose] public section

/-!
# Universele nulbudget-zware-lijnstelling voor rang 6 op dertien punten

Antigravity — Gemini 4 Neon (Extra High), 6 december 2026. Privé.

Voor elke lineaire ruimte `F` op `Fin 13` met een 6-lijn `L` geldt zonder enumeratie of
K=0-aanname:

* `heavy0_card_le`: het aantal lijnen in `ph1 F L {L}` met minstens 12 conflicten in
  `ph1 F L {L}` is hoogstens `10`.
* `heavy_of_zero_budget`: zodra `u F L = 0`, `L ∈ fixed` en `f = fun _ => 0`, voldoet
  de zware-lijnvoorwaarde van `LL.rule6h` onvoorwaardelijk (`wt6 = 0` en hoogstens 9
  zware buren < 12).
-/

namespace EFL13K0Census
open Finset LL EFL13C9Census

section Helpers
variable {F : Finset Line} {L : Line}

/-- De buitenpuntenverzameling heeft grootte 7 bij `L.card = 6`. -/
theorem card_outside_seven (h6 : L.card = 6) : (univ \ L).card = 7 := by
  rw [card_sdiff_of_subset (subset_univ L), card_univ, Fintype.card_fin, h6]

/-- Bij een 6-lijn heeft elk ankerpunt hoogstens 3 verankerde lijnen. -/
theorem r_le_three (g : Space F) (h6 : L.card = 6) {a : P} (ha : a ∈ L) : r F L a ≤ 3 := by
  have hb := left_budget g ha
  rw [card_outside_seven h6] at hb
  omega

/-- Bij `u F L = 0` en `L.card = 6` zijn er geen ongebruikte ankers. -/
theorem unused_eq_empty_of_u0 (h6 : L.card = 6) (hu : u F L = 0) : Unused F L = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨aL, r0⟩ := mem_filter.1 ha
  obtain ⟨N, hNA, aN⟩ := used_of h6 hu a aL
  have hpos : 0 < r F L a := card_pos.2 ⟨N, mem_thru.2 ⟨hNA, aN⟩⟩
  omega

/-- Basiseigenschappen van lijnen in `ph1 F L {L}`. -/
theorem mem_ph1_base {M : Line} (hM : M ∈ ph1 F L {L}) :
    M ∈ F ∧ M ≠ L ∧ 2 ≤ (M \ L).card ∧ ¬ (M ∈ Out F L ∧ M.card = 2) := by
  obtain ⟨hMs, hno2⟩ := mem_filter.1 hM
  obtain ⟨hMHp, hne⟩ := mem_sdiff.1 hMs
  have hne' : M ≠ L := fun e => hne (mem_singleton.2 e)
  obtain ⟨hMF, hor⟩ := mem_filter.1 hMHp
  rcases hor with e | two
  · exact absurd e hne'
  · exact ⟨hMF, hne', two, hno2⟩

/-- Een lijn in `ph1 F L {L}` met precies twee buitenpunten is verankerd. -/
theorem anc_of_ph1_card2 {M : Line} (hM : M ∈ ph1 F L {L}) (h2 : (M \ L).card = 2) :
    M ∈ Anc F L := by
  obtain ⟨hMF, hne, hge, hno2⟩ := mem_ph1_base hM
  have hMHp : M ∈ Hp F L := mem_filter.2 ⟨hMF, Or.inr hge⟩
  rcases hp_cases hMHp with rfl | hA | hO
  · exact absurd rfl hne
  · exact hA
  · exfalso
    apply hno2
    refine ⟨hO, ?_⟩
    rwa [out_sdiff hO] at h2

/-- Voor elk buitenpunt `x ∉ L` zijn de buitenresten `(N \ L).erase x` van lijnen `N ∈ ph1 F L {L}`
door `x` paarsgewijs disjunct binnen `(univ \ L).erase x`. -/
theorem thru_base_sum_le (g : Space F) (h6 : L.card = 6) {x : P} (hx : x ∉ L) :
    ∑ N ∈ thru (ph1 F L {L}) x, ((N \ L).erase x).card ≤ 6 := by
  set T := thru (ph1 F L {L}) x
  have pd : (T : Set Line).PairwiseDisjoint (fun N => (N \ L).erase x) := by
    intro M hM N hN ne
    rw [Function.onFun, disjoint_left]
    intro y yM yN
    have fM := (mem_ph1_base (mem_thru.1 hM).1).1
    have fN := (mem_ph1_base (mem_thru.1 hN).1).1
    exact ne (g.eq fM fN (ne_of_mem_erase yM).symm (mem_thru.1 hM).2
      (mem_sdiff.1 (mem_of_mem_erase yM)).1 (mem_thru.1 hN).2
      (mem_sdiff.1 (mem_of_mem_erase yN)).1)
  have sub : T.biUnion (fun N => (N \ L).erase x) ⊆ (univ \ L).erase x := by
    intro y hy
    obtain ⟨N, -, yN⟩ := mem_biUnion.1 hy
    exact mem_erase.2 ⟨ne_of_mem_erase yN,
      mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 (mem_of_mem_erase yN)).2⟩⟩
  have hb := card_le_card sub
  rw [card_biUnion pd, card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hx⟩),
    card_outside_seven h6] at hb
  exact hb

theorem thru_base_card_le (g : Space F) (h6 : L.card = 6) {x : P} (hx : x ∉ L) :
    (thru (ph1 F L {L}) x).card ≤ 6 := by
  have hsum := thru_base_sum_le g h6 hx
  have hlow : (thru (ph1 F L {L}) x).card * 1 ≤
      ∑ N ∈ thru (ph1 F L {L}) x, ((N \ L).erase x).card := by
    refine card_nsmul_le_sum _ _ 1 (fun N hN => ?_)
    have hge := (mem_ph1_base (mem_thru.1 hN).1).2.2.1
    have hxN : x ∈ N \ L := mem_sdiff.2 ⟨(mem_thru.1 hN).2, hx⟩
    rw [card_erase_of_mem hxN]
    omega
  omega

/-- Een buitenpunt met 6 basislijnen ligt op geen enkele basislijn met ≥ 3 buitenpunten. -/
theorem not_mem_of_thru_six (g : Space F) (h6 : L.card = 6) {x : P} (hx : x ∉ L)
    (hdeg : (thru (ph1 F L {L}) x).card = 6) {N : Line} (hN : N ∈ ph1 F L {L})
    (h3 : 3 ≤ (N \ L).card) : x ∉ N := by
  intro hxN
  set T := thru (ph1 F L {L}) x
  have hNT : N ∈ T := mem_thru.2 ⟨hN, hxN⟩
  have hsum := thru_base_sum_le g h6 hx
  rw [← add_sum_erase _ _ hNT] at hsum
  have hNge : 2 ≤ ((N \ L).erase x).card := by
    rw [card_erase_of_mem (mem_sdiff.2 ⟨hxN, hx⟩)]
    omega
  have hrest : (T.erase N).card * 1 ≤ ∑ M ∈ T.erase N, ((M \ L).erase x).card := by
    refine card_nsmul_le_sum _ _ 1 (fun M hM => ?_)
    have hMT := mem_of_mem_erase hM
    have hge := (mem_ph1_base (mem_thru.1 hMT).1).2.2.1
    rw [card_erase_of_mem (mem_sdiff.2 ⟨(mem_thru.1 hMT).2, hx⟩)]
    omega
  have her : (T.erase N).card = 5 := by rw [card_erase_of_mem hNT, hdeg]
  omega

/-- Als `x ∉ L` precies 6 basislijnen heeft, bereikt een basislijn door `x` elk ander buitenpunt `y`. -/
theorem exists_base_of_thru_six (g : Space F) (h6 : L.card = 6) {x y : P}
    (hx : x ∉ L) (hy : y ∉ L) (hxy : x ≠ y) (hdeg : (thru (ph1 F L {L}) x).card = 6) :
    ∃ N ∈ ph1 F L {L}, x ∈ N ∧ y ∈ N := by
  set T := thru (ph1 F L {L}) x
  have pd : (T : Set Line).PairwiseDisjoint (fun N => (N \ L).erase x) := by
    intro M hM N hN ne
    rw [Function.onFun, disjoint_left]
    intro z zM zN
    exact ne (g.eq (mem_ph1_base (mem_thru.1 hM).1).1 (mem_ph1_base (mem_thru.1 hN).1).1
      (ne_of_mem_erase zM).symm (mem_thru.1 hM).2 (mem_sdiff.1 (mem_of_mem_erase zM)).1
      (mem_thru.1 hN).2 (mem_sdiff.1 (mem_of_mem_erase zN)).1)
  have sub : T.biUnion (fun N => (N \ L).erase x) ⊆ (univ \ L).erase x := by
    intro z hz
    obtain ⟨N, -, zN⟩ := mem_biUnion.1 hz
    exact mem_erase.2 ⟨ne_of_mem_erase zN,
      mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 (mem_of_mem_erase zN)).2⟩⟩
  have hge : 6 ≤ (T.biUnion (fun N => (N \ L).erase x)).card := by
    rw [card_biUnion pd]
    have hlow : T.card * 1 ≤ ∑ N ∈ T, ((N \ L).erase x).card := by
      refine card_nsmul_le_sum _ _ 1 (fun N hN => ?_)
      have h2 := (mem_ph1_base (mem_thru.1 hN).1).2.2.1
      rw [card_erase_of_mem (mem_sdiff.2 ⟨(mem_thru.1 hN).2, hx⟩)]
      omega
    omega
  have heq : T.biUnion (fun N => (N \ L).erase x) = (univ \ L).erase x := by
    apply eq_of_subset_of_card_le sub
    rw [card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hx⟩), card_outside_seven h6]
    exact hge
  have hy' : y ∈ T.biUnion (fun N => (N \ L).erase x) := by
    rw [heq]
    exact mem_erase.2 ⟨hxy.symm, mem_sdiff.2 ⟨mem_univ _, hy⟩⟩
  obtain ⟨N, hNT, hyN⟩ := mem_biUnion.1 hy'
  exact ⟨N, (mem_thru.1 hNT).1, (mem_thru.1 hNT).2, (mem_sdiff.1 (mem_of_mem_erase hyN)).1⟩

/-- Het totaal aantal verankerde lijnen bij een 6-lijn is hoogstens 18. -/
theorem anc_card_le_eighteen (g : Space F) (h6 : L.card = 6) : (Anc F L).card ≤ 18 := by
  have hsub : Anc F L ⊆ L.biUnion (thru (Anc F L)) := by
    intro N hN
    obtain ⟨a, haN, haL⟩ := not_disjoint_iff.1 (mem_filter.1 hN).2.2.1
    exact mem_biUnion.2 ⟨a, haL, mem_thru.2 ⟨hN, haN⟩⟩
  calc
    (Anc F L).card ≤ (L.biUnion (thru (Anc F L))).card := card_le_card hsub
    _ ≤ ∑ a ∈ L, (thru (Anc F L) a).card := card_biUnion_le
    _ ≤ L.card * 3 := by
      simpa using sum_le_card_nsmul L (fun a => (thru (Anc F L) a).card) 3
        (fun a ha => r_le_three g h6 ha)
    _ = 18 := by rw [h6]

/-- Paarbudget op de 7 buitenpunten: `|B2| + 3|B3| ≤ 21`. -/
theorem base_pair_budget (g : Space F) (h6 : L.card = 6) :
    ((ph1 F L {L}).filter (fun N => (N \ L).card = 2)).card +
      3 * ((ph1 F L {L}).filter (fun N => 3 ≤ (N \ L).card)).card ≤ 21 := by
  classical
  set B := ph1 F L {L}
  set B2 := B.filter (fun N => (N \ L).card = 2)
  set B3 := B.filter (fun N => 3 ≤ (N \ L).card)
  have pd : (B : Set Line).PairwiseDisjoint (fun N => (N \ L).powersetCard 2) := by
    intro M hM N hN ne
    rw [Function.onFun, disjoint_left]
    intro p hpM hpN
    obtain ⟨pM, hp2⟩ := mem_powersetCard.1 hpM
    obtain ⟨pN, -⟩ := mem_powersetCard.1 hpN
    have hsub : p ⊆ M ∩ N := fun z hz =>
      mem_inter.2 ⟨(mem_sdiff.1 (pM hz)).1, (mem_sdiff.1 (pN hz)).1⟩
    have hlin := g.linear M (mem_ph1_base hM).1 N (mem_ph1_base hN).1 ne
    have := card_le_card hsub
    omega
  have sub : B.biUnion (fun N => (N \ L).powersetCard 2) ⊆ (univ \ L).powersetCard 2 := by
    intro p hp
    obtain ⟨N, -, hpN⟩ := mem_biUnion.1 hp
    obtain ⟨pN, hp2⟩ := mem_powersetCard.1 hpN
    exact mem_powersetCard.2 ⟨fun z hz => mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 (pN hz)).2⟩, hp2⟩
  have htop : ∑ N ∈ B, (N \ L).card.choose 2 ≤ 21 := by
    have hb := card_le_card sub
    rw [card_biUnion pd, card_powersetCard, card_outside_seven h6] at hb
    simp only [card_powersetCard] at hb
    exact hb.trans (by decide)
  have hpart : B = B2 ∪ B3 := by
    ext N
    simp only [B2, B3, mem_union, mem_filter]
    constructor
    · intro hN
      have h2 := (mem_ph1_base hN).2.2.1
      by_cases e : (N \ L).card = 2
      · exact Or.inl ⟨hN, e⟩
      · exact Or.inr ⟨hN, by omega⟩
    · rintro (⟨hN, -⟩ | ⟨hN, -⟩) <;> exact hN
  have hdisj : Disjoint B2 B3 := by
    rw [disjoint_left]
    intro N h2 h3
    have := (mem_filter.1 h2).2
    have := (mem_filter.1 h3).2
    omega
  have hlow : B2.card + 3 * B3.card ≤ ∑ N ∈ B, (N \ L).card.choose 2 := by
    rw [hpart, sum_union hdisj]
    apply Nat.add_le_add
    · have := card_nsmul_le_sum B2 (fun N => (N \ L).card.choose 2) 1 (fun N hN => by
        rw [(mem_filter.1 hN).2]; decide)
      simpa using this
    · have := card_nsmul_le_sum B3 (fun N => (N \ L).card.choose 2) 3 (fun N hN => by
        have h3 := (mem_filter.1 hN).2
        have : Nat.choose 3 2 ≤ (N \ L).card.choose 2 := Nat.choose_le_choose 2 h3
        simpa using this)
      simpa [mul_comm] using this
  omega

/-- Hoogstens 4 buitenpunten liggen op 6 basislijnen. -/
theorem S6_card_le_four (g : Space F) (h6 : L.card = 6) :
    ((univ \ L).filter (fun x => (thru (ph1 F L {L}) x).card = 6)).card ≤ 4 := by
  classical
  set B := ph1 F L {L}
  set B3 := B.filter (fun N => 3 ≤ (N \ L).card)
  set S6 := (univ \ L).filter (fun x => (thru B x).card = 6)
  by_cases hne : B3.Nonempty
  · obtain ⟨N0, hN0⟩ := hne
    obtain ⟨hN0B, h3⟩ := mem_filter.1 hN0
    have hsub : S6 ⊆ (univ \ L) \ (N0 \ L) := by
      intro x hx
      obtain ⟨hxX, hx6⟩ := mem_filter.1 hx
      refine mem_sdiff.2 ⟨hxX, fun hxN0 => ?_⟩
      exact not_mem_of_thru_six g h6 (mem_sdiff.1 hxX).2 hx6 hN0B h3 (mem_sdiff.1 hxN0).1
    have hsubN : N0 \ L ⊆ univ \ L := fun z hz =>
      mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩
    have hc := card_le_card hsub
    rw [card_sdiff_of_subset hsubN, card_outside_seven h6] at hc
    omega
  · rw [not_nonempty_iff_eq_empty] at hne
    have hB2 : ∀ N ∈ B, (N \ L).card = 2 := by
      intro N hN
      have hge := (mem_ph1_base hN).2.2.1
      by_contra hne2
      have hmem : N ∈ B3 := mem_filter.2 ⟨hN, by omega⟩
      rw [hne] at hmem
      exact notMem_empty _ hmem
    have hBAnc : B ⊆ Anc F L := fun N hN => anc_of_ph1_card2 hN (hB2 N hN)
    have hB18 : B.card ≤ 18 := (card_le_card hBAnc).trans (anc_card_le_eighteen g h6)
    have hinc : ∑ x ∈ univ \ L, (thru B x).card = 2 * B.card := by
      have h1 : ∑ x ∈ univ \ L, (thru B x).card =
          ∑ x ∈ univ \ L, ∑ N ∈ B, if x ∈ N then 1 else 0 := by
        apply sum_congr rfl
        intro x _
        rw [thru, card_filter]
      rw [h1, sum_comm]
      have h2 : ∑ N ∈ B, ∑ x ∈ univ \ L, (if x ∈ N then 1 else 0) =
          ∑ N ∈ B, (N \ L).card := by
        apply sum_congr rfl
        intro N _
        rw [← card_filter]
        congr 1
        ext x
        simp only [mem_filter, mem_sdiff, mem_univ, true_and]
        tauto
      rw [h2]
      have h3 : ∑ N ∈ B, (N \ L).card = ∑ _N ∈ B, 2 := sum_congr rfl (fun N hN => hB2 N hN)
      rw [h3, sum_const]
      simp [mul_comm]
    have hother : ∀ y ∈ (univ \ L) \ S6, S6.card ≤ (thru B y).card := by
      intro y hy
      have hyL : y ∉ L := (mem_sdiff.1 (mem_sdiff.1 hy).1).2
      apply countVia S6 (thru B y) (fun x N => x ∈ N)
      · intro x hx
        have hxL : x ∉ L := (mem_sdiff.1 (mem_filter.1 hx).1).2
        have hxy : x ≠ y := fun e => (mem_sdiff.1 hy).2 (e ▸ hx)
        obtain ⟨N, hNB, hxN, hyN⟩ :=
          exists_base_of_thru_six g h6 hxL hyL hxy (mem_filter.1 hx).2
        exact ⟨N, mem_thru.2 ⟨hNB, hyN⟩, hxN⟩
      · intro x hx x' hx' N hN hxN hx'N
        have hNB := (mem_thru.1 hN).1
        have hyN := (mem_thru.1 hN).2
        have hxL : x ∉ L := (mem_sdiff.1 (mem_filter.1 hx).1).2
        have hx'L : x' ∉ L := (mem_sdiff.1 (mem_filter.1 hx').1).2
        have hxy : x ≠ y := fun e => (mem_sdiff.1 hy).2 (e ▸ hx)
        have hx'y : x' ≠ y := fun e => (mem_sdiff.1 hy).2 (e ▸ hx')
        by_contra hxx'
        have hsub3 : ({x, x', y} : Finset P) ⊆ N \ L := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_sdiff.2 ⟨hxN, hxL⟩
          · exact mem_sdiff.2 ⟨hx'N, hx'L⟩
          · exact mem_sdiff.2 ⟨hyN, hyL⟩
        have hc3 : ({x, x', y} : Finset P).card = 3 := by
          rw [card_insert_of_notMem (by simp [hxx', hxy]), card_pair hx'y]
        have h2 := hB2 N hNB
        have := card_le_card hsub3
        omega
    have hS6sub : S6 ⊆ univ \ L := filter_subset _ _
    have hsplit : ∑ x ∈ univ \ L, (thru B x).card =
        ∑ x ∈ S6, (thru B x).card + ∑ y ∈ (univ \ L) \ S6, (thru B y).card := by
      rw [← sum_sdiff hS6sub, add_comm]
    have hs1 : ∑ x ∈ S6, (thru B x).card = 6 * S6.card := by
      have : ∑ x ∈ S6, (thru B x).card = ∑ _x ∈ S6, 6 :=
        sum_congr rfl (fun x hx => (mem_filter.1 hx).2)
      rw [this, sum_const]
      simp [mul_comm]
    have hs2 : ((univ \ L) \ S6).card * S6.card ≤ ∑ y ∈ (univ \ L) \ S6, (thru B y).card := by
      simpa using card_nsmul_le_sum ((univ \ L) \ S6) (fun y => (thru B y).card) S6.card hother
    have hrem : ((univ \ L) \ S6).card = 7 - S6.card := by
      rw [card_sdiff_of_subset (filter_subset _ _), card_outside_seven h6]
    have hle7 : S6.card ≤ 7 := by
      have := card_le_card (filter_subset (fun x => (thru B x).card = 6) (univ \ L))
      rwa [card_outside_seven h6] at this
    rw [hrem] at hs2
    have hbound : 6 * S6.card + (7 - S6.card) * S6.card ≤ 36 := by omega
    by_contra hgt
    have h5 : S6.card = 5 ∨ S6.card = 6 ∨ S6.card = 7 := by omega
    rcases h5 with h | h | h <;> rw [h] at hbound <;> omega

/-- Een 0-zware lijn met twee buitenpunten heeft beide buitenpunten in `S6`. -/
theorem heavy_B2_sdiff_subset_S6 (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {M : Line} (hM : M ∈ ph1 F L {L}) (h2 : (M \ L).card = 2)
    (hheavy : 12 ≤ ((ph1 F L {L}).filter (Conf M)).card) :
    M \ L ⊆ (univ \ L).filter (fun x => (thru (ph1 F L {L}) x).card = 6) := by
  classical
  set B := ph1 F L {L}
  have hMA : M ∈ Anc F L := anc_of_ph1_card2 hM h2
  have hMF := (mem_ph1_base hM).1
  have hML := (mem_ph1_base hM).2.1
  obtain ⟨u, v, huv, hMLuv⟩ := card_eq_two.1 h2
  have huM : u ∈ M := (mem_sdiff.1 (hMLuv ▸ mem_insert_self u {v})).1
  have huL : u ∉ L := (mem_sdiff.1 (hMLuv ▸ mem_insert_self u {v})).2
  have hvM : v ∈ M := (mem_sdiff.1 (hMLuv ▸ mem_insert_of_mem (mem_singleton_self v))).1
  have hvL : v ∉ L := (mem_sdiff.1 (hMLuv ▸ mem_insert_of_mem (mem_singleton_self v))).2
  obtain ⟨a, haM, haL⟩ := not_disjoint_iff.1 (mem_filter.1 hMA).2.2.1
  have hMsub : M ⊆ {a, u, v} := by
    intro z hz
    by_cases hzL : z ∈ L
    · have hm1 := meet_le g hL hMF hML
      have eza := card_le_one.1 hm1 z (mem_inter.2 ⟨hz, hzL⟩) a (mem_inter.2 ⟨haM, haL⟩)
      rw [eza]; exact mem_insert_self _ _
    · have hzuv : z ∈ ({u, v} : Finset P) := hMLuv ▸ mem_sdiff.2 ⟨hz, hzL⟩
      exact mem_insert_of_mem hzuv
  have hconf_sub : B.filter (Conf M) ⊆
      ((thru (Anc F L) a).erase M) ∪ ((thru B u).erase M) ∪ ((thru B v).erase M) := by
    intro N hN
    obtain ⟨hNB, hne, hmeet⟩ := mem_filter.1 hN
    obtain ⟨z, hzM, hzN⟩ := not_disjoint_iff.1 hmeet
    have hz3 := hMsub hzM
    simp only [mem_insert, mem_singleton] at hz3
    rcases hz3 with rfl | rfl | rfl
    · have hNA : N ∈ Anc F L := by
        obtain ⟨hNF, hNL, hNge, -⟩ := mem_ph1_base hNB
        exact mem_filter.2 ⟨hNF, hNL, not_disjoint_iff.2 ⟨z, hzN, haL⟩, hNge⟩
      exact mem_union_left _ (mem_union_left _ (mem_erase.2 ⟨hne.symm, mem_thru.2 ⟨hNA, hzN⟩⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_erase.2 ⟨hne.symm, mem_thru.2 ⟨hNB, hzN⟩⟩))
    · exact mem_union_right _ (mem_erase.2 ⟨hne.symm, mem_thru.2 ⟨hNB, hzN⟩⟩)
  have hca : ((thru (Anc F L) a).erase M).card ≤ 2 := by
    rw [card_erase_of_mem (mem_thru.2 ⟨hMA, haM⟩)]
    have := r_le_three g h6 haL
    unfold r at this
    omega
  have hcu : ((thru B u).erase M).card = (thru B u).card - 1 :=
    card_erase_of_mem (mem_thru.2 ⟨hM, huM⟩)
  have hcv : ((thru B v).erase M).card = (thru B v).card - 1 :=
    card_erase_of_mem (mem_thru.2 ⟨hM, hvM⟩)
  have htu : (thru B u).card ≤ 6 := thru_base_card_le g h6 huL
  have htv : (thru B v).card ≤ 6 := thru_base_card_le g h6 hvL
  have htot := (card_le_card hconf_sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have h12 : 12 ≤ (B.filter (Conf M)).card := hheavy
  have hu6 : (thru B u).card = 6 := by omega
  have hv6 : (thru B v).card = 6 := by omega
  intro z hz
  rw [hMLuv] at hz
  rcases mem_insert.1 hz with rfl | hz
  · exact mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, huL⟩, hu6⟩
  · rw [mem_singleton.1 hz]
    exact mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hvL⟩, hv6⟩

/-- **Hoofdstelling (nulbudget-zware-lijnen).** In elke lineaire ruimte op 13 punten met een
6-lijn `L` hebben hoogstens 10 lijnen van `ph1 F L {L}` minstens 12 buren in `ph1 F L {L}`. -/
theorem heavy0_card_le (g : Space F) (hL : L ∈ F) (h6 : L.card = 6) :
    ((ph1 F L {L}).filter (fun M => 12 ≤ ((ph1 F L {L}).filter (Conf M)).card)).card ≤ 10 := by
  classical
  set B := ph1 F L {L}
  set H0 := B.filter (fun M => 12 ≤ (B.filter (Conf M)).card)
  set B2 := B.filter (fun N => (N \ L).card = 2)
  set B3 := B.filter (fun N => 3 ≤ (N \ L).card)
  have hpb : B2.card + 3 * B3.card ≤ 21 := base_pair_budget g h6
  by_cases h5 : 5 ≤ B3.card
  · have hpart : B ⊆ B2 ∪ B3 := by
      intro N hN
      have h2 := (mem_ph1_base hN).2.2.1
      by_cases e : (N \ L).card = 2
      · exact mem_union_left _ (mem_filter.2 ⟨hN, e⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hN, by omega⟩)
    have hB11 : B.card ≤ 11 := by
      have := (card_le_card hpart).trans (card_union_le _ _)
      omega
    have hH0 : H0 = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro M hM
      obtain ⟨hMB, h12⟩ := mem_filter.1 hM
      have hsub : B.filter (Conf M) ⊆ B.erase M := fun N hN =>
        mem_erase.2 ⟨(mem_filter.1 hN).2.1.symm, (mem_filter.1 hN).1⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem hMB] at hc
      omega
    rw [hH0]; simp
  · set S6 := (univ \ L).filter (fun x => (thru B x).card = 6)
    have hH2_le : (H0 ∩ B2).card ≤ 6 := by
      have hinj : (H0 ∩ B2).card ≤ (S6.powersetCard 2).card := by
        apply card_le_card_of_injOn (fun M => M \ L)
        · intro M hM
          obtain ⟨hMH0, hMB2⟩ := mem_inter.1 hM
          obtain ⟨hMB, h12⟩ := mem_filter.1 hMH0
          have h2 := (mem_filter.1 hMB2).2
          exact mem_powersetCard.2 ⟨heavy_B2_sdiff_subset_S6 g hL h6 hMB h2 h12, h2⟩
        · intro M hM N hN heq
          have hMB := (mem_filter.1 (mem_inter.1 hM).1).1
          have hNB := (mem_filter.1 (mem_inter.1 hN).1).1
          have h2 := (mem_filter.1 (mem_inter.1 hM).2).2
          obtain ⟨u, v, huv, hMLuv⟩ := card_eq_two.1 h2
          have huM : u ∈ M := (mem_sdiff.1 (hMLuv ▸ mem_insert_self u {v})).1
          have hvM : v ∈ M := (mem_sdiff.1 (hMLuv ▸ mem_insert_of_mem (mem_singleton_self v))).1
          have hNLuv : N \ L = {u, v} := heq.symm.trans hMLuv
          have huN : u ∈ N := (mem_sdiff.1 (hNLuv ▸ mem_insert_self u {v})).1
          have hvN : v ∈ N := (mem_sdiff.1 (hNLuv ▸ mem_insert_of_mem (mem_singleton_self v))).1
          exact g.eq (mem_ph1_base hMB).1 (mem_ph1_base hNB).1 huv huM hvM huN hvN
      have hS6 : S6.card ≤ 4 := S6_card_le_four g h6
      have hch : S6.card.choose 2 ≤ 6 := (Nat.choose_le_choose 2 hS6).trans (by decide)
      rw [card_powersetCard] at hinj
      omega
    have hcov : H0 ⊆ (H0 ∩ B2) ∪ B3 := by
      intro M hM
      have hMB := (mem_filter.1 hM).1
      have h2 := (mem_ph1_base hMB).2.2.1
      by_cases e : (M \ L).card = 2
      · exact mem_union_left _ (mem_inter.2 ⟨hM, mem_filter.2 ⟨hMB, e⟩⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hMB, by omega⟩)
    have hc := (card_le_card hcov).trans (card_union_le _ _)
    omega

/-- Bij `u F L = 0`, `L ∈ fixed` en `f = fun _ => 0` is `wt6 = 0` voor elke lijn. -/
theorem wt6_eq_zero_of_zero_budget (h6 : L.card = 6) (hu : u F L = 0)
    (fixed : Finset Line) (pm : P → P) (γ : Fin 13) (M : Line) :
    wt6 F L fixed (fun _ => 0) pm γ M = 0 := by
  classical
  unfold wt6
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro c hc
  obtain ⟨hc0, hor⟩ := mem_inter.1 hc
  have hne0 : c ≠ 0 := (mem_erase.1 hc0).1
  rcases mem_union.1 hor with him | hfb
  · obtain ⟨-, -, rfl⟩ := mem_image.1 him
    exact hne0 rfl
  · unfold forb6 at hfb
    split_ifs at hfb with hex
    · obtain ⟨a, ha, -⟩ := hex
      rw [unused_eq_empty_of_u0 h6 hu] at ha
      exact notMem_empty _ ha
    · exact notMem_empty _ hfb

/-- Ontlaadt de zware-lijnvoorwaarde van `LL.rule6h` voor elke nulbudgetkeuze bij `u F L = 0`. -/
theorem heavy_of_zero_budget (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hu : u F L = 0) {fixed : Finset Line} (Lfix : L ∈ fixed)
    (pm : P → P) (γ : Fin 13) :
    ∀ M ∈ heavyOf (ph1 F L fixed) (wt6 F L fixed (fun _ => 0) pm γ),
      wt6 F L fixed (fun _ => 0) pm γ M +
        ((heavyOf (ph1 F L fixed) (wt6 F L fixed (fun _ => 0) pm γ)).filter (Conf M)).card < 12 := by
  classical
  intro M hM
  rw [wt6_eq_zero_of_zero_budget h6 hu fixed pm γ M, zero_add]
  set B := ph1 F L {L}
  set H0 := B.filter (fun N => 12 ≤ (B.filter (Conf N)).card)
  have hph_sub : ph1 F L fixed ⊆ B := by
    intro N hN
    obtain ⟨hNs, hno2⟩ := mem_filter.1 hN
    obtain ⟨hNHp, hNnf⟩ := mem_sdiff.1 hNs
    exact mem_filter.2 ⟨mem_sdiff.2 ⟨hNHp, fun h => hNnf (mem_singleton.1 h ▸ Lfix)⟩, hno2⟩
  have hH_sub : heavyOf (ph1 F L fixed) (wt6 F L fixed (fun _ => 0) pm γ) ⊆ H0 := by
    intro N hN
    obtain ⟨hNp, h12⟩ := mem_filter.1 hN
    rw [wt6_eq_zero_of_zero_budget h6 hu fixed pm γ N, zero_add] at h12
    exact mem_filter.2 ⟨hph_sub hNp, h12.trans (card_le_card (filter_subset_filter _ hph_sub))⟩
  have hlt : ((heavyOf (ph1 F L fixed) (wt6 F L fixed (fun _ => 0) pm γ)).filter (Conf M)).card ≤
      H0.card :=
    card_le_card ((filter_subset _ _).trans hH_sub)
  have h10 : H0.card ≤ 10 := heavy0_card_le g hL h6
  omega

end Helpers


end EFL13K0Census

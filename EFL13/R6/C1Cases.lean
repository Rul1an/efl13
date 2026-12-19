module
public import EFL13.R6.C1D6
@[expose] public section

/-!
# Sluiting van c1 voor alle niet-K₇ buitenruimten (`(D6 F L).card ≤ 4`)

Antigravity — Gemini 4 Neon (Extra High), 7 december 2026. Privé.

Zonder enumeratie over de 22 niet-K₇ buitenruimten bewijzen we rechtstreeks vanuit
`LL.Space F`, `L ∈ F`, `L.card = 6`, `K F L = 0` en `0 < u F L`:

* `c1_colorable_d6_le2`: alle 21 buitenruimten met `|D6| ∈ {0, 1, 2}`, voor alle `1 ≤ u ≤ 6`;
* `c1_colorable_d6_eq3`: de 4-lijnruimte (`|D6| = 3`, ruimte 20), voor alle `1 ≤ u ≤ 6`;
* `c1_colorable_d6_eq4`: de 3-lijnruimte (`|D6| = 4`, ruimte 22), voor alle `1 ≤ u ≤ 6`
  (inclusief het `|Pi| = 5`-geval bij `u = 4` en het expliciete bipartiete Hall-ruillemma bij `u ≤ 3`).
-/

namespace EFL13C1Census
open Finset LL EFL13C9Census EFL13K0Census

section NonK7Cases
variable {F : Finset Line} {L : Line}

/-- Bij `u F L = 6` zijn er geen verankerde lijnen, `Pi = ∅`, en ligt elke `Hp`-lijn ≠ `L` in `Out`. -/
theorem anc_empty_of_u6 (g : Space F) (hL : L ∈ F) (h6 : L.card = 6) (hu6 : u F L = 6) :
    Anc F L = ∅ ∧ Pi F L = ∅ ∧ ∀ N ∈ Hp F L, N ≠ L → N ∈ Out F L := by
  have hzero : ∀ a ∈ L, r F L a = 0 := by
    intro a haL
    by_contra hpos
    have h1 : 1 ≤ (L.filter (fun b => 0 < r F L b)).card :=
      card_pos.2 ⟨a, mem_filter.2 ⟨haL, by omega⟩⟩
    unfold u at hu6
    omega
  have hAnc0 : Anc F L = ∅ := by
    rw [← card_eq_zero, anc_card_eq_sum_r g hL]
    exact sum_eq_zero hzero
  have hPi0 : Pi F L = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨-, a, haL, hdem, -⟩ := mem_filter.1 hx
    have hpos : 0 < r F L a := (mem_filter.1 hdem).2.1
    have h0 := hzero a haL
    omega
  refine ⟨hAnc0, hPi0, fun N hNH hNL => ?_⟩
  rcases hp_cases hNH with rfl | hA | hO
  · exact (hNL rfl).elim
  · rw [hAnc0] at hA; exact (notMem_empty _ hA).elim
  · exact hO

/-- Aantal vrije punten buiten een 1-lijn `Cg = {N}` met `(N \ L).card = 2` is precies 5. -/
theorem free_card_singleton_pair (h6 : L.card = 6) {N : Line} (h2 : (N \ L).card = 2) :
    ((univ \ L).filter (fun x => ∀ M ∈ ({N} : Finset Line), x ∉ M)).card = 5 := by
  have heq : (univ \ L).filter (fun x => ∀ M ∈ ({N} : Finset Line), x ∉ M) =
      (univ \ L) \ (N \ L) := by
    ext x; simp only [mem_sdiff, mem_filter, mem_singleton, mem_univ, true_and]
    constructor
    · rintro ⟨hxL, h⟩; exact ⟨hxL, fun ⟨hxN, _⟩ => h N rfl hxN⟩
    · rintro ⟨hxL, h⟩; refine ⟨hxL, fun M hM hxM => h ⟨hM ▸ hxM, hxL⟩⟩
  rw [heq, card_sdiff_of_subset (fun z hz => mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩),
    card_outside_seven h6, h2]

/-- Aantal vrije punten buiten twee lijnen `Cg = {N1, N2}` met `(Ni \ L).card = 2` is minstens 3. -/
theorem free_card_pair_lines (h6 : L.card = 6) {N1 N2 : Line}
    (h1 : (N1 \ L).card = 2) (h2 : (N2 \ L).card = 2) :
    3 ≤ ((univ \ L).filter (fun x => ∀ M ∈ ({N1, N2} : Finset Line), x ∉ M)).card := by
  have heq : (univ \ L).filter (fun x => ∀ M ∈ ({N1, N2} : Finset Line), x ∉ M) =
      (univ \ L) \ ((N1 \ L) ∪ (N2 \ L)) := by
    ext x; simp only [mem_filter, mem_sdiff, mem_union, mem_insert, mem_singleton, mem_univ, true_and]
    constructor
    · rintro ⟨hxL, hall⟩
      exact ⟨hxL, fun h => by rcases h with ⟨hN, -⟩ | ⟨hN, -⟩; exact hall N1 (Or.inl rfl) hN; exact hall N2 (Or.inr rfl) hN⟩
    · rintro ⟨hxL, hno⟩
      refine ⟨hxL, fun M hM hxM => hno ?_⟩
      rcases hM with rfl | rfl
      · exact Or.inl ⟨hxM, hxL⟩
      · exact Or.inr ⟨hxM, hxL⟩
  have hsub : (N1 \ L) ∪ (N2 \ L) ⊆ univ \ L :=
    union_subset (fun z hz => mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩)
      (fun z hz => mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩)
  rw [heq, card_sdiff_of_subset hsub, card_outside_seven h6]
  have hu := card_union_le (N1 \ L) (N2 \ L)
  omega

/-- Universeel hulplemma: als `M0 ⊆ Out F L` heel `Pi F L` dekt, `u F L ≤ 5` en hoogstens 2 punten
van `D6 F L` onbedekt blijven door `M0`, dan is `F` 13-kleurbaar. -/
theorem colorable_of_d0_le2 (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hK : K F L = 0) (hu : 0 < u F L) (hu5 : u F L ≤ 5)
    (M0 : Finset Line) (hM0_out : M0 ⊆ Out F L) (hM0_match : IsMatch M0)
    (hM0_pi : ∀ x ∈ Pi F L, ∃ M ∈ M0, x ∈ M)
    (hD0 : ((D6 F L).filter (fun x => ∀ M ∈ M0, x ∉ M)).card ≤ 2) :
    EFL13Completion.Colorable F := by
  classical
  set D0 := (D6 F L).filter (fun x => ∀ M ∈ M0, x ∉ M)
  have hcases : D0.card = 0 ∨ D0.card = 1 ∨ D0.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hD0e : D0 = ∅ := card_eq_zero.1 h0
    refine colorable_of_c1_cover g hL h6 hK hu M0 hM0_out hM0_match hM0_pi ∅
      (empty_subset _) (by simp [IsMatch]) ?_ ?_
    · intro x hxD
      left
      by_contra hno; push Not at hno
      have : x ∈ D0 := mem_filter.2 ⟨hxD, hno⟩
      rw [hD0e] at this; exact notMem_empty _ this
    · have : (univ \ L).filter (fun x => ∀ N ∈ (∅ : Finset Line), x ∉ N) = univ \ L := by
        ext x; simp
      rw [this, card_outside_seven h6]; omega
  · obtain ⟨d, hdEq⟩ := card_eq_one.1 h1
    have hdD0 : d ∈ D0 := hdEq ▸ mem_singleton_self d
    obtain ⟨hdD6, hd_noM0⟩ := mem_filter.1 hdD0
    have hdX : d ∈ univ \ L := (mem_filter.1 hdD6).1
    obtain ⟨y, hy⟩ := card_pos.1
      (by rw [card_erase_of_mem hdX, card_outside_seven h6]; omega : 0 < ((univ \ L).erase d).card)
    have hyd : y ≠ d := ne_of_mem_erase hy
    have hyL : y ∉ L := (mem_sdiff.1 (mem_of_mem_erase hy)).2
    obtain ⟨N, hNH, hNL, hNeq⟩ := d6_pair_line g h6 hdD6 hyL hyd.symm
    have hdN : d ∈ N := (mem_sdiff.1 (hNeq ▸ mem_insert_self d {y})).1
    have hNnot0 : N ∉ insert L M0 := by
      intro h; rcases mem_insert.1 h with rfl | hM0
      · exact hNL rfl
      · exact hd_noM0 N hM0 hdN
    have hN2 : (N \ L).card = 2 := by rw [hNeq, card_pair hyd.symm]
    refine colorable_of_c1_cover g hL h6 hK hu M0 hM0_out hM0_match hM0_pi {N}
      (singleton_subset_iff.2 (mem_sdiff.2 ⟨hNH, hNnot0⟩)) (by simp [IsMatch]) ?_ ?_
    · intro x hxD
      by_cases hcov : ∃ M ∈ M0, x ∈ M
      · exact Or.inl hcov
      · push Not at hcov
        have hxD0 : x ∈ D0 := mem_filter.2 ⟨hxD, hcov⟩
        have hxd : x = d := mem_singleton.1 (hdEq ▸ hxD0)
        exact Or.inr ⟨N, mem_singleton_self _, hxd ▸ hdN⟩
    · rw [free_card_singleton_pair h6 hN2]; omega
  · obtain ⟨d1, d2, hd12, hdEq⟩ := card_eq_two.1 h2
    have hd1D0 : d1 ∈ D0 := hdEq ▸ mem_insert_self d1 {d2}
    have hd2D0 : d2 ∈ D0 := hdEq ▸ mem_insert_of_mem (mem_singleton_self d2)
    obtain ⟨hd1D6, hd1_noM0⟩ := mem_filter.1 hd1D0
    obtain ⟨hd2D6, -⟩ := mem_filter.1 hd2D0
    have hd2L : d2 ∉ L := (mem_sdiff.1 (mem_filter.1 hd2D6).1).2
    obtain ⟨N, hNH, hNL, hNeq⟩ := d6_pair_line g h6 hd1D6 hd2L hd12
    have hd1N : d1 ∈ N := (mem_sdiff.1 (hNeq ▸ mem_insert_self d1 {d2})).1
    have hd2N : d2 ∈ N := (mem_sdiff.1 (hNeq ▸ mem_insert_of_mem (mem_singleton_self d2))).1
    have hNnot0 : N ∉ insert L M0 := by
      intro h; rcases mem_insert.1 h with rfl | hM0
      · exact hNL rfl
      · exact hd1_noM0 N hM0 hd1N
    have hN2 : (N \ L).card = 2 := by rw [hNeq, card_pair hd12]
    refine colorable_of_c1_cover g hL h6 hK hu M0 hM0_out hM0_match hM0_pi {N}
      (singleton_subset_iff.2 (mem_sdiff.2 ⟨hNH, hNnot0⟩)) (by simp [IsMatch]) ?_ ?_
    · intro x hxD
      by_cases hcov : ∃ M ∈ M0, x ∈ M
      · exact Or.inl hcov
      · push Not at hcov
        have hxD0 : x ∈ ({d1, d2} : Finset P) := hdEq ▸ mem_filter.2 ⟨hxD, hcov⟩
        rcases mem_insert.1 hxD0 with rfl | hxD0
        · exact Or.inr ⟨N, mem_singleton_self _, hd1N⟩
        · rw [mem_singleton.1 hxD0]; exact Or.inr ⟨N, mem_singleton_self _, hd2N⟩
    · rw [free_card_singleton_pair h6 hN2]; omega

/-! ## Geval 1: `(D6 F L).card ≤ 2` (21 buitenruimten) -/

theorem c1_colorable_d6_le2 (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hK : K F L = 0) (hu : 0 < u F L) (hd : (D6 F L).card ≤ 2) :
    EFL13Completion.Colorable F := by
  classical
  by_cases hu6 : u F L = 6
  · obtain ⟨-, hPi0, hOut⟩ := anc_empty_of_u6 g hL h6 hu6
    have hfree7 : u F L ≤ ((univ \ L).filter (fun x => ∀ N ∈ (∅ : Finset Line), x ∉ N)).card := by
      have : (univ \ L).filter (fun x => ∀ N ∈ (∅ : Finset Line), x ∉ N) = univ \ L := by ext x; simp
      rw [this, card_outside_seven h6]; omega
    have hcases : (D6 F L).card = 0 ∨ (D6 F L).card = 1 ∨ (D6 F L).card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · refine colorable_of_c1_cover g hL h6 hK hu ∅ (empty_subset _) (by simp [IsMatch])
        (fun x hx => by rw [hPi0] at hx; exact (notMem_empty _ hx).elim)
        ∅ (empty_subset _) (by simp [IsMatch])
        (fun x hx => by rw [card_eq_zero.1 h0] at hx; exact (notMem_empty _ hx).elim) hfree7
    · obtain ⟨v, hvEq⟩ := card_eq_one.1 h1
      have hvD : v ∈ D6 F L := hvEq ▸ mem_singleton_self v
      have hvX : v ∈ univ \ L := (mem_filter.1 hvD).1
      obtain ⟨y, hy⟩ := card_pos.1
        (by rw [card_erase_of_mem hvX, card_outside_seven h6]; omega : 0 < ((univ \ L).erase v).card)
      obtain ⟨N, hNH, hNL, hNeq⟩ :=
        d6_pair_line g h6 hvD (mem_sdiff.1 (mem_of_mem_erase hy)).2 (ne_of_mem_erase hy).symm
      have hvN : v ∈ N := (mem_sdiff.1 (hNeq ▸ mem_insert_self v {y})).1
      refine colorable_of_c1_cover g hL h6 hK hu {N} (singleton_subset_iff.2 (hOut N hNH hNL))
        (by simp [IsMatch]) (fun x hx => by rw [hPi0] at hx; exact (notMem_empty _ hx).elim)
        ∅ (empty_subset _) (by simp [IsMatch]) ?_ hfree7
      intro x hx; have hxv : x = v := mem_singleton.1 (hvEq ▸ hx); rw [hxv]
      exact Or.inl ⟨N, mem_singleton_self _, hvN⟩
    · obtain ⟨v1, v2, hv12, hvEq⟩ := card_eq_two.1 h2
      have hv1D : v1 ∈ D6 F L := hvEq ▸ mem_insert_self v1 {v2}
      have hv2D : v2 ∈ D6 F L := hvEq ▸ mem_insert_of_mem (mem_singleton_self v2)
      obtain ⟨N, hNH, hNL, hNeq⟩ :=
        d6_pair_line g h6 hv1D (mem_sdiff.1 (mem_filter.1 hv2D).1).2 hv12
      have hv1N : v1 ∈ N := (mem_sdiff.1 (hNeq ▸ mem_insert_self v1 {v2})).1
      have hv2N : v2 ∈ N := (mem_sdiff.1 (hNeq ▸ mem_insert_of_mem (mem_singleton_self v2))).1
      refine colorable_of_c1_cover g hL h6 hK hu {N} (singleton_subset_iff.2 (hOut N hNH hNL))
        (by simp [IsMatch]) (fun x hx => by rw [hPi0] at hx; exact (notMem_empty _ hx).elim)
        ∅ (empty_subset _) (by simp [IsMatch]) ?_ hfree7
      intro x hx
      rcases mem_insert.1 (hvEq ▸ hx) with rfl | hx'
      · exact Or.inl ⟨N, mem_singleton_self _, hv1N⟩
      · rw [mem_singleton.1 hx']; exact Or.inl ⟨N, mem_singleton_self _, hv2N⟩
  · have hu5 : u F L ≤ 5 := by unfold u at *; omega
    have hPi4 : (Pi F L).card ≤ 4 := pi_card_le_four_of_d6_le3 g hL h6 (by omega)
    obtain ⟨M0, hM0_out, hM0_match, hM0_pi⟩ :=
      exists_out_matching_cover_le4 g h6 (Pi F L) (filter_subset _ _) hPi4
        (fun x hx => pi_o_ge_four g h6 hx)
    have hD0 : ((D6 F L).filter (fun x => ∀ M ∈ M0, x ∉ M)).card ≤ 2 :=
      (card_le_card (filter_subset _ _)).trans hd
    exact colorable_of_d0_le2 g hL h6 hK hu hu5 M0 hM0_out hM0_match hM0_pi hD0

/-! ## Geval 2: `(D6 F L).card = 3` (ruimte 20: 4-lijn `Q = X \ D6`) -/

/-- Hulplemma: twee lijnen in `Hp F L` met disjuncte buitenprojecties zijn disjunct op `Fin 13`
tenzij ze hetzelfde ankerpunt in `L` delen. -/
theorem disjoint_of_sdiff_disjoint_and_anc_disjoint {M N : Line}
    (hsd : Disjoint (M \ L) (N \ L)) (hL : Disjoint (M ∩ L) (N ∩ L)) : Disjoint M N := by
  rw [disjoint_left]
  intro z hzM hzN
  by_cases hzL : z ∈ L
  · exact disjoint_left.1 hL (mem_inter.2 ⟨hzM, hzL⟩) (mem_inter.2 ⟨hzN, hzL⟩)
  · exact disjoint_left.1 hsd (mem_sdiff.2 ⟨hzM, hzL⟩) (mem_sdiff.2 ⟨hzN, hzL⟩)

theorem c1_colorable_d6_eq3 (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    (hK : K F L = 0) (hu : 0 < u F L) (hd3 : (D6 F L).card = 3) :
    EFL13Completion.Colorable F := by
  classical
  have hseven := card_outside_seven h6
  have hD6sub : D6 F L ⊆ univ \ L := filter_subset _ _
  obtain ⟨NQ, hNQH, hNQL, hNQeq⟩ := d6_card_three_is_quad g h6 hd3
  set Q := (univ \ L) \ D6 F L
  have hQ4 : Q.card = 4 := by rw [card_sdiff_of_subset hD6sub, hseven, hd3]
  -- Enumereer de drie punten v1, v2, v3 van D6:
  obtain ⟨v1, hv1D⟩ := card_pos.1 (by omega : 0 < (D6 F L).card)
  obtain ⟨v2, v3, hv23, hDer⟩ := card_eq_two.1
    (by rw [card_erase_of_mem hv1D, hd3] : ((D6 F L).erase v1).card = 2)
  have hv2D : v2 ∈ D6 F L := mem_of_mem_erase (hDer ▸ mem_insert_self v2 {v3})
  have hv3D : v3 ∈ D6 F L := mem_of_mem_erase (hDer ▸ mem_insert_of_mem (mem_singleton_self v3))
  have hv12 : v1 ≠ v2 := (ne_of_mem_erase (hDer ▸ mem_insert_self v2 {v3})).symm
  have hv13 : v1 ≠ v3 := (ne_of_mem_erase (hDer ▸ mem_insert_of_mem (mem_singleton_self v3))).symm
  have hv1L : v1 ∉ L := (mem_sdiff.1 (hD6sub hv1D)).2
  have hv2L : v2 ∉ L := (mem_sdiff.1 (hD6sub hv2D)).2
  have hv3L : v3 ∉ L := (mem_sdiff.1 (hD6sub hv3D)).2
  have hD6_eq : D6 F L = {v1, v2, v3} := by
    ext z; constructor
    · intro hz
      by_cases e1 : z = v1
      · rw [e1]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (hDer ▸ mem_erase.2 ⟨e1, hz⟩)
    · intro hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
  obtain ⟨N12, hN12H, hN12L, hN12eq⟩ := d6_pair_line g h6 hv1D hv2L hv12
  obtain ⟨N13, hN13H, hN13L, hN13eq⟩ := d6_pair_line g h6 hv1D hv3L hv13
  obtain ⟨N23, hN23H, hN23L, hN23eq⟩ := d6_pair_line g h6 hv2D hv3L hv23
  -- Elk punt q ∈ Q heeft o(q) ≤ 4 (want NQ gebruikt 3 andere punten).
  have hQo4 : ∀ q ∈ Q, o F L q ≤ 4 := by
    intro q hqQ
    have hqL : q ∉ L := (mem_sdiff.1 (mem_sdiff.1 hqQ).1).2
    have hqNQ : q ∈ NQ \ L := by rw [hNQeq]; exact hqQ
    set T := thru (Anc F L) q ∪ thru (Out F L) q
    have hNQT : NQ ∈ T := by
      rcases hp_cases hNQH with rfl | hA | hO
      · exact (hNQL rfl).elim
      · exact mem_union_left _ (mem_thru.2 ⟨hA, (mem_sdiff.1 hqNQ).1⟩)
      · exact mem_union_right _ (mem_thru.2 ⟨hO, (mem_sdiff.1 hqNQ).1⟩)
    have hsum := thru_anc_out_sum_le g h6 hqL
    rw [← add_sum_erase _ _ hNQT] at hsum
    have hNQ3 : ((NQ \ L).erase q).card = 3 := by
      rw [card_erase_of_mem hqNQ, hNQeq]; exact by omega
    have hrest : (T.erase NQ).card * 1 ≤ ∑ M ∈ T.erase NQ, ((M \ L).erase q).card := by
      refine card_nsmul_le_sum _ _ 1 (fun M hM => ?_)
      rcases mem_union.1 (mem_of_mem_erase hM) with hA | hO
      · have h2 := (mem_filter.1 (mem_thru.1 hA).1).2.2.2
        rw [card_erase_of_mem (mem_sdiff.2 ⟨(mem_thru.1 hA).2, hqL⟩)]; omega
      · obtain ⟨hMF, hdisj⟩ := mem_filter.1 (mem_thru.1 hO).1
        rw [card_erase_of_mem (mem_sdiff.2 ⟨(mem_thru.1 hO).2, hqL⟩),
          sdiff_eq_self_of_disjoint hdisj]
        have := g.size M hMF; omega
    have hTeq : T.card = (thru (Anc F L) q).card + o F L q :=
      card_union_of_disjoint thru_anc_out_disjoint
    rw [card_erase_of_mem hNQT] at hrest
    omega
  -- Gevalsplitsing op u F L ∈ {6, 5, 4, 1..3}:
  by_cases hu6 : u F L = 6
  · obtain ⟨-, hPi0, hOut⟩ := anc_empty_of_u6 g hL h6 hu6
    obtain ⟨q, hqQ⟩ := card_pos.1 (by omega : 0 < Q.card)
    have hqL : q ∉ L := (mem_sdiff.1 (mem_sdiff.1 hqQ).1).2
    have hv3q : v3 ≠ q := fun e => (mem_sdiff.1 hqQ).2 (e ▸ hv3D)
    obtain ⟨Nq, hNqH, hNqL, hNqeq⟩ := d6_pair_line g h6 hv3D hqL hv3q
    have hN12O : N12 ∈ Out F L := hOut N12 hN12H hN12L
    have hNqO : Nq ∈ Out F L := hOut Nq hNqH hNqL
    have hdisj : Disjoint N12 Nq := by
      rw [← out_sdiff hN12O, ← out_sdiff hNqO, hN12eq, hNqeq]
      exact disj_pair hv13 (fun e => (mem_sdiff.1 hqQ).2 (e ▸ hv1D))
        hv23 (fun e => (mem_sdiff.1 hqQ).2 (e ▸ hv2D))
    refine colorable_of_c1_cover g hL h6 hK hu {N12, Nq} ?_ (match_two hdisj)
      (fun x hx => by rw [hPi0] at hx; exact (notMem_empty _ hx).elim)
      ∅ (empty_subset _) (by simp [IsMatch]) ?_ ?_
    · intro M hM; rcases mem_insert.1 hM with rfl | hM
      · exact hN12O
      · rw [mem_singleton.1 hM]; exact hNqO
    · intro x hx
      rw [hD6_eq] at hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl ⟨N12, mem_insert_self _ _, (mem_sdiff.1 (hN12eq ▸ mem_insert_self _ _)).1⟩
      · exact Or.inl ⟨N12, mem_insert_self _ _,
          (mem_sdiff.1 (hN12eq ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
      · exact Or.inl ⟨Nq, mem_insert_of_mem (mem_singleton_self _),
          (mem_sdiff.1 (hNqeq ▸ mem_insert_self _ _)).1⟩
    · have : (univ \ L).filter (fun x => ∀ N ∈ (∅ : Finset Line), x ∉ N) = univ \ L := by ext x; simp
      rw [this, hseven]; omega
  · have hu5 : u F L ≤ 5 := by unfold u at *; omega
    -- Hulplemma: bij u ≥ 4 (`q ≤ 2`) ligt minstens één van N12, N13, N23 in Out F L.
    have hex_d6_out : 4 ≤ u F L → ∃ E ∈ ({N12, N13, N23} : Finset Line), E ∈ Out F L := by
      intro hu4
      by_contra hno; push Not at hno
      have hA : ∀ E ∈ ({N12, N13, N23} : Finset Line), E ∈ Anc F L := by
        intro E hE
        have hnotO := hno E hE
        simp only [mem_insert, mem_singleton] at hE
        rcases hE with rfl | rfl | rfl
        · rcases hp_cases hN12H with h | h | h
          · exact (hN12L h).elim
          · exact h
          · exact (hnotO h).elim
        · rcases hp_cases hN13H with h | h | h
          · exact (hN13L h).elim
          · exact h
          · exact (hnotO h).elim
        · rcases hp_cases hN23H with h | h | h
          · exact (hN23L h).elim
          · exact h
          · exact (hnotO h).elim
      have h12A := hA N12 (mem_insert_self _ _)
      have h13A := hA N13 (mem_insert_of_mem (mem_insert_self _ _))
      have h23A := hA N23 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      obtain ⟨a12, ha12N, ha12L⟩ := not_disjoint_iff.1 (mem_filter.1 h12A).2.2.1
      obtain ⟨a13, ha13N, ha13L⟩ := not_disjoint_iff.1 (mem_filter.1 h13A).2.2.1
      obtain ⟨a23, ha23N, ha23L⟩ := not_disjoint_iff.1 (mem_filter.1 h23A).2.2.1
      have hv1_12 : v1 ∈ N12 := (mem_sdiff.1 (hN12eq ▸ mem_insert_self _ _)).1
      have hv2_12 : v2 ∈ N12 := (mem_sdiff.1 (hN12eq ▸ mem_insert_of_mem (mem_singleton_self _))).1
      have hv1_13 : v1 ∈ N13 := (mem_sdiff.1 (hN13eq ▸ mem_insert_self _ _)).1
      have hv3_13 : v3 ∈ N13 := (mem_sdiff.1 (hN13eq ▸ mem_insert_of_mem (mem_singleton_self _))).1
      have hv2_23 : v2 ∈ N23 := (mem_sdiff.1 (hN23eq ▸ mem_insert_self _ _)).1
      have hv3_23 : v3 ∈ N23 := (mem_sdiff.1 (hN23eq ▸ mem_insert_of_mem (mem_singleton_self _))).1
      have h12_13 : a12 ≠ a13 := fun e => by
        have hEq := g.eq (mem_filter.1 h12A).1 (mem_filter.1 h13A).1
          (fun h : a12 = v1 => hv1L (h ▸ ha12L)) ha12N hv1_12 (e ▸ ha13N) hv1_13
        have : v2 ∈ N13 \ L := mem_sdiff.2 ⟨hEq ▸ hv2_12, hv2L⟩
        rw [hN13eq] at this; simp [hv12.symm, hv23] at this
      have h12_23 : a12 ≠ a23 := fun e => by
        have hEq := g.eq (mem_filter.1 h12A).1 (mem_filter.1 h23A).1
          (fun h : a12 = v2 => hv2L (h ▸ ha12L)) ha12N hv2_12 (e ▸ ha23N) hv2_23
        have : v1 ∈ N23 \ L := mem_sdiff.2 ⟨hEq ▸ hv1_12, hv1L⟩
        rw [hN23eq] at this; simp [hv12, hv13] at this
      have h13_23 : a13 ≠ a23 := fun e => by
        have hEq := g.eq (mem_filter.1 h13A).1 (mem_filter.1 h23A).1
          (fun h : a13 = v3 => hv3L (h ▸ ha13L)) ha13N hv3_13 (e ▸ ha23N) hv3_23
        have : v1 ∈ N23 \ L := mem_sdiff.2 ⟨hEq ▸ hv1_13, hv1L⟩
        rw [hN23eq] at this; simp [hv12, hv13] at this
      have hsub : ({a12, a13, a23} : Finset P) ⊆ L.filter (fun a => 0 < r F L a) := by
        intro a ha
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact mem_filter.2 ⟨ha12L, card_pos.2 ⟨N12, mem_thru.2 ⟨h12A, ha12N⟩⟩⟩
        · exact mem_filter.2 ⟨ha13L, card_pos.2 ⟨N13, mem_thru.2 ⟨h13A, ha13N⟩⟩⟩
        · exact mem_filter.2 ⟨ha23L, card_pos.2 ⟨N23, mem_thru.2 ⟨h23A, ha23N⟩⟩⟩
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (by simp [h12_13, h12_23]), card_pair h13_23] at hc
      unfold u at hu4
      omega
    have hPi4 : (Pi F L).card ≤ 4 := pi_card_le_four_of_d6_le3 g hL h6 (by omega)
    obtain ⟨M0, hM0_out, hM0_match, hM0_pi⟩ :=
      exists_out_matching_cover_le4 g h6 (Pi F L) (filter_subset _ _) hPi4
        (fun x hx => pi_o_ge_four g h6 hx)
    by_cases hD0_le2 : ((D6 F L).filter (fun x => ∀ M ∈ M0, x ∉ M)).card ≤ 2
    · exact colorable_of_d0_le2 g hL h6 hK hu hu5 M0 hM0_out hM0_match hM0_pi hD0_le2
    · -- Alle drie punten van D6 zijn onbedekt door M0!
      have hD6_noM0 : ∀ v ∈ D6 F L, ∀ M ∈ M0, v ∉ M := by
        have hsub : (D6 F L).filter (fun x => ∀ M ∈ M0, x ∉ M) ⊆ D6 F L := filter_subset _ _
        have heq : (D6 F L).filter (fun x => ∀ M ∈ M0, x ∉ M) = D6 F L :=
          eq_of_subset_of_card_le hsub (by omega)
        intro v hv
        exact (mem_filter.1 (heq.symm ▸ hv)).2
      by_cases hu3 : u F L ≤ 3
      · -- u ≤ 3: neem Cg = {N12, Nq} met q ∈ Q zó dat Nq disjunct is van N12 op Fin 13.
        have hN12_not0 : N12 ∉ insert L M0 := by
          intro h; rcases mem_insert.1 h with rfl | hM
          · exact hN12L rfl
          · exact hD6_noM0 v1 hv1D N12 hM (mem_sdiff.1 (hN12eq ▸ mem_insert_self _ _)).1
        -- Kies q ∈ Q waarvoor de unieke lijn Nq door {v3, q} geen anker deelt met N12.
        have hex_q : ∃ q ∈ Q, ∃ Nq ∈ Hp F L, Nq ≠ L ∧ Nq \ L = {v3, q} ∧ Disjoint N12 Nq := by
          by_cases hN12L_e : N12 ∩ L = ∅
          · obtain ⟨q, hqQ⟩ := card_pos.1 (by omega : 0 < Q.card)
            have hqL : q ∉ L := (mem_sdiff.1 (mem_sdiff.1 hqQ).1).2
            have hv3q : v3 ≠ q := fun e => (mem_sdiff.1 hqQ).2 (e ▸ hv3D)
            obtain ⟨Nq, hNqH, hNqL, hNqeq⟩ := d6_pair_line g h6 hv3D hqL hv3q
            refine ⟨q, hqQ, Nq, hNqH, hNqL, hNqeq, disjoint_of_sdiff_disjoint_and_anc_disjoint (L := L) ?_ ?_⟩
            · rw [hN12eq, hNqeq]
              exact disj_pair hv13 (fun e => (mem_sdiff.1 hqQ).2 (e ▸ hv1D))
                hv23 (fun e => (mem_sdiff.1 hqQ).2 (e ▸ hv2D))
            · rw [hN12L_e]; exact disjoint_empty_left _
          · obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 hN12L_e
            obtain ⟨haN12, haL⟩ := mem_inter.1 ha
            have hN12L_sub : N12 ∩ L ⊆ {a} := by
              intro b hb
              have hm := meet_le g hL (mem_filter.1 hN12H).1 hN12L
              exact mem_singleton.2 (card_le_one.1 hm b hb a ha)
            -- Hoogstens één q ∈ Q heeft a ∈ Nq (via g.complete a v3).
            obtain ⟨Mav, hMavF, haMav, hv3Mav⟩ := g.complete a v3 (fun e => hv3L (e ▸ haL))
            -- Aantal punten q ∈ Q die op Mav liggen is hoogstens 1 (want Nq heeft grootte 2 buiten L!).
            have hMav_le1 : (Q.filter (fun q => q ∈ Mav)).card ≤ 1 := by
              rw [card_le_one]
              intro q1 hq1 q2 hq2
              by_contra h12
              have hq1Q := (mem_filter.1 hq1).1
              have hq1L : q1 ∉ L := (mem_sdiff.1 (mem_sdiff.1 hq1Q).1).2
              have hMavH : Mav ∈ Hp F L := by
                have hsub : ({v3, q1} : Finset P) ⊆ Mav \ L := by
                  intro z hz; rcases mem_insert.1 hz with rfl | hz
                  · exact mem_sdiff.2 ⟨hv3Mav, hv3L⟩
                  · rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨(mem_filter.1 hq1).2, hq1L⟩
                have hc := card_le_card hsub
                have hv31' : v3 ≠ q1 := fun e : v3 = q1 => (mem_sdiff.1 hq1Q).2 (e ▸ hv3D)
                rw [card_pair hv31'] at hc
                exact mem_filter.2 ⟨hMavF, Or.inr hc⟩
              have hMav2 := d6_all_pairs g h6 hv3D hMavH (fun e => hv3L (e ▸ hv3Mav)) hv3Mav
              have hsub3 : ({v3, q1, q2} : Finset P) ⊆ Mav \ L := by
                intro z hz; simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact mem_sdiff.2 ⟨hv3Mav, hv3L⟩
                · exact mem_sdiff.2 ⟨(mem_filter.1 hq1).2, hq1L⟩
                · exact mem_sdiff.2 ⟨(mem_filter.1 hq2).2,
                    (mem_sdiff.1 (mem_sdiff.1 (mem_filter.1 hq2).1).1).2⟩
              have hc := card_le_card hsub3
              have hv31 : v3 ≠ q1 := fun e => (mem_sdiff.1 hq1Q).2 (e ▸ hv3D)
              have hv32 : v3 ≠ q2 := fun e => (mem_sdiff.1 (mem_filter.1 hq2).1).2 (e ▸ hv3D)
              rw [card_insert_of_notMem (by simp [hv31, hv32]), card_pair h12] at hc
              omega
            have hsp := card_filter_add_card_filter_not (s := Q) (fun q => q ∈ Mav)
            obtain ⟨q, hq⟩ := card_pos.1 (by omega : 0 < (Q.filter (fun q => q ∉ Mav)).card)
            obtain ⟨hqQ, hqnot⟩ := mem_filter.1 hq
            have hqL : q ∉ L := (mem_sdiff.1 (mem_sdiff.1 hqQ).1).2
            have hv3q : v3 ≠ q := fun e => (mem_sdiff.1 hqQ).2 (e ▸ hv3D)
            obtain ⟨Nq, hNqH, hNqL, hNqeq⟩ := d6_pair_line g h6 hv3D hqL hv3q
            have ha_not_Nq : a ∉ Nq := by
              intro haNq
              have hEq := g.eq (mem_filter.1 hNqH).1 hMavF (fun e : a = v3 => hv3L (e ▸ haL))
                haNq (mem_sdiff.1 (hNqeq ▸ mem_insert_self _ _)).1 haMav hv3Mav
              exact hqnot (hEq ▸ (mem_sdiff.1 (hNqeq ▸ mem_insert_of_mem (mem_singleton_self _))).1)
            refine ⟨q, hqQ, Nq, hNqH, hNqL, hNqeq, disjoint_of_sdiff_disjoint_and_anc_disjoint (L := L) ?_ ?_⟩
            · rw [hN12eq, hNqeq]
              exact disj_pair hv13 (fun e => (mem_sdiff.1 hqQ).2 (e ▸ hv1D))
                hv23 (fun e => (mem_sdiff.1 hqQ).2 (e ▸ hv2D))
            · rw [disjoint_left]; intro b hb1 hb2
              have hba : b = a := mem_singleton.1 (hN12L_sub hb1)
              exact ha_not_Nq (hba ▸ (mem_inter.1 hb2).1)
        obtain ⟨q, hqQ, Nq, hNqH, hNqL, hNqeq, hdisj⟩ := hex_q
        have hv3q : v3 ≠ q := fun e => (mem_sdiff.1 hqQ).2 (e ▸ hv3D)
        have hNq_not0 : Nq ∉ insert L M0 := by
          intro h; rcases mem_insert.1 h with rfl | hM
          · exact hNqL rfl
          · exact hD6_noM0 v3 hv3D Nq hM (mem_sdiff.1 (hNqeq ▸ mem_insert_self _ _)).1
        refine colorable_of_c1_cover g hL h6 hK hu M0 hM0_out hM0_match hM0_pi {N12, Nq} ?_
          (match_two hdisj) ?_ ?_
        · intro M hM; rcases mem_insert.1 hM with rfl | hM
          · exact mem_sdiff.2 ⟨hN12H, hN12_not0⟩
          · rw [mem_singleton.1 hM]; exact mem_sdiff.2 ⟨hNqH, hNq_not0⟩
        · intro x hx
          rw [hD6_eq] at hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact Or.inr ⟨N12, mem_insert_self _ _, (mem_sdiff.1 (hN12eq ▸ mem_insert_self _ _)).1⟩
          · exact Or.inr ⟨N12, mem_insert_self _ _,
              (mem_sdiff.1 (hN12eq ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
          · exact Or.inr ⟨Nq, mem_insert_of_mem (mem_singleton_self _),
              (mem_sdiff.1 (hNqeq ▸ mem_insert_self _ _)).1⟩
        · have hfree3 := free_card_pair_lines h6
            (by rw [hN12eq, card_pair hv12]) (by rw [hNqeq, card_pair hv3q])
          omega
      · -- u ∈ {4, 5}: voeg een buitenlijn E ∈ {N12, N13, N23} ∩ Out toe aan M0!
        -- Alle lijnen van M0 mijden D6, dus elke M ∈ M0 ligt binnen Q = X \ D6, en is dus disjunct van E!
        obtain ⟨E, hE3, hEout⟩ := hex_d6_out (by omega)
        have hEsub : E ⊆ D6 F L := by
          have hEd : E \ L = E := out_sdiff hEout
          rw [← hEd]
          simp only [mem_insert, mem_singleton] at hE3
          rcases hE3 with rfl | rfl | rfl
          · rw [hN12eq]; intro z hz; rcases mem_insert.1 hz with rfl | hz
            · exact hv1D
            · rw [mem_singleton.1 hz]; exact hv2D
          · rw [hN13eq]; intro z hz; rcases mem_insert.1 hz with rfl | hz
            · exact hv1D
            · rw [mem_singleton.1 hz]; exact hv3D
          · rw [hN23eq]; intro z hz; rcases mem_insert.1 hz with rfl | hz
            · exact hv2D
            · rw [mem_singleton.1 hz]; exact hv3D
        have hEdisj : ∀ M ∈ M0, Disjoint E M := fun M hM => by
          rw [disjoint_left]; intro z hzE hzM
          exact hD6_noM0 z (hEsub hzE) M hM hzM
        have hM0'_match : IsMatch (insert E M0) := by
          intro A hA B hB hne
          rcases mem_insert.1 hA with rfl | hA' <;> rcases mem_insert.1 hB with rfl | hB'
          · exact (hne rfl).elim
          · exact hEdisj B hB'
          · exact (hEdisj A hA').symm
          · exact hM0_match A hA' B hB' hne
        have hE_ge2 : 2 ≤ E.card := g.size E (mem_filter.1 hEout).1
        have hD0_le1 : ((D6 F L).filter (fun x => ∀ M ∈ insert E M0, x ∉ M)).card ≤ 2 := by
          have hsub : (D6 F L).filter (fun x => ∀ M ∈ insert E M0, x ∉ M) ⊆ D6 F L \ E := by
            intro z hz
            exact mem_sdiff.2 ⟨(mem_filter.1 hz).1, (mem_filter.1 hz).2 E (mem_insert_self _ _)⟩
          have hc := card_le_card hsub
          rw [card_sdiff_of_subset hEsub, hd3] at hc
          omega
        exact colorable_of_d0_le2 g hL h6 hK hu hu5 (insert E M0) (insert_subset hEout hM0_out)
          hM0'_match (fun x hx => let ⟨M, hM, hxM⟩ := hM0_pi x hx; ⟨M, mem_insert_of_mem hM, hxM⟩)
          hD0_le1

end NonK7Cases


end EFL13C1Census

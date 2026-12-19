module
public import EFL13.M25Two.Exterior25
@[expose] public section

namespace EFL13M25TwoQuads
open Finset EFL13Geometry
variable {Q A C : Family} {F : Line}

private theorem row_avoids (g : EFLLeeg15.Lineair Q)
    (rC : C ⊆ exterior Q F) (sc : (C.biUnion id).card ≤ 3)
    {x : Fin 13} (hx : x ∈ F) (four : (star (anchored Q F) x).card = 4) :
    ∃ L ∈ star (anchored Q F) x, Disjoint L (C.biUnion id) := by
  by_contra! dis
  have meet (L : Line) (hl : L ∈ star (anchored Q F) x) :
      ∃ y, y ∈ L ∧ y ∈ C.biUnion id := not_disjoint_iff.mp (dis L hl)
  choose! w hw using meet
  have inc : (star (anchored Q F) x).card ≤ (C.biUnion id).card := by
    apply card_le_card_of_injOn w
    · exact fun L h => (hw L h).2
    · intro L hl M hm eq
      obtain ⟨P, hp, wp⟩ := mem_biUnion.mp (hw L hl).2
      have ne : w L ≠ x := fun e => disjoint_left.mp (mem_filter.mp (rC hp)).2 wp (e.symm ▸ hx)
      have qL := (mem_erase.mp (mem_left (mem_filter.mp hl).1)).2
      have qM := (mem_erase.mp (mem_left (mem_filter.mp hm).1)).2
      exact EFLLeeg15.uniekL g qL qM ne (hw L hl).1 (mem_filter.mp hl).2
        (eq ▸ (hw M hm).1) (mem_filter.mp hm).2
  omega

/-- Adding at most one exterior triple preserves a twelve-colouring of
the anchored portion in the two-quad, five-pair range. -/
theorem anchored_plus_twelve (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (p5 : count Q 2 ≤ 5) (q2 : count Q 4 ≤ 2)
    (ce : C ⊆ exterior Q F) (small : C.card ≤ 1) (three : ∀ L ∈ C, L.card = 3) :
    EFLCritical.Colorable (anchored Q F ∪ C) 12 := by
  let A := anchored Q F
  let G := A ∪ C
  have subA : A ⊆ Q.erase F := filter_subset _ _
  have subAQ : A ⊆ Q := subA.trans (erase_subset _ _)
  have hit (L : Line) (hL : L ∈ A) : ¬ Disjoint L F := (mem_filter.mp hL).2
  let high := F.filter (fun x => 5 ≤ (star A x).card)
  have ar (x : Fin 13) (hx : x ∈ F) :
      (star A x).card = (rowRank A x 2).card + (rowRank A x 3).card + (rowRank A x 4).card ∧
      (rowRank A x 2).card + 2*(rowRank A x 3).card + 3*(rowRank A x 4).card = 8 :=
    m24_row_arithmetic g hF f5 rk hx
  have max_row (x : Fin 13) (hx : x ∈ F) : (star A x).card ≤ 6 := by
    have ⟨a,b⟩ := ar x hx
    have pp : (rowRank A x 2).card ≤ 5 :=
      (rank_le (show star A x ⊆ Q from (filter_subset _ _).trans subAQ) 2).trans p5
    omega
  have pair_high (x : Fin 13) (hx : x ∈ high) : 2 ≤ (rowRank A x 2).card := by
    obtain ⟨hxF,hx5⟩ := mem_filter.mp hx
    have ⟨a,b⟩ := ar x hxF
    omega
  have high_two : high.card ≤ 2 := by
    have lo := sum_le_sum pair_high
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at lo
    have hi := sum_le_sum_of_subset_of_nonneg (filter_subset (fun x => 5 ≤ (star A x).card) F)
      (f := fun x => (rowRank A x 2).card) (fun _ _ _ => Nat.zero_le _)
    change (∑ x ∈ high, (rowRank A x 2).card) ≤ _ at hi
    have total : ∑ x ∈ F, (rowRank A x 2).card ≤ 5 := by
      change ∑ x ∈ F, (rowRank (anchored Q F) x 2).card ≤ 5
      rw [anchored_rank_sum g.linear hF]
      exact (rank_le subAQ 2).trans p5
    omega
  have fewT : (high.biUnion (fun x => rowRank A x 3)).card ≤ 6 := by
    have cap (x : Fin 13) (hx : x ∈ high) : (rowRank A x 3).card ≤ 3 := by
      have b := (ar x (mem_filter.mp hx).1).2
      have := pair_high x hx
      omega
    have b := card_biUnion_le.trans (sum_le_sum cap)
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at b
    omega
  let S := (atRank A 4 ∪ high.biUnion (fun x => rowRank A x 3)) ∪ C
  have s9 : S.card ≤ 9 := by
    have b := card_union_le (atRank A 4 ∪ high.biUnion (fun x => rowRank A x 3)) C
    have h := card_union_le (atRank A 4) (high.biUnion (fun x => rowRank A x 3))
    have q := (rank_le subAQ 4).trans q2
    change S.card ≤ _ at b
    omega
  have extra (L : Line) : (EFLCritical.neighbors G L \ A) ⊆ C := by
    intro M hM
    obtain ⟨n,na⟩ := mem_sdiff.mp hM
    have hG := (mem_erase.mp (mem_filter.mp n).1).2
    change M ∈ A ∪ C at hG
    exact (mem_union.mp hG).resolve_left na
  have extra_small (L : Line) : (EFLCritical.neighbors G L \ A).card ≤ 1 :=
    (card_le_card (extra L)).trans small
  have pairSmall (L : Line) (hL : L ∈ A) (l2 : L.card = 2) :
      (EFLCritical.neighbors G L).card ≤ 11 := by
    obtain ⟨x,hxL,hxF⟩ := not_disjoint_iff.mp (hit L hL)
    have b := EFLReserveRows.anchored_neighbors (H := G) g hF f5 subA hit hL hxF hxL
    change _ ≤ (star A x).card - 1 + 4*(L.card-1) + _ at b
    have := max_row x hxF
    have := extra_small L
    omega
  have unionC : (C.biUnion id).card ≤ 3 := by
    have b := card_biUnion_le (s := C) (t := id)
    have eq : ∑ L ∈ C, (id L).card = ∑ _L ∈ C, 3 :=
      sum_congr rfl (fun L hl => three L hl)
    rw [eq,sum_const,nsmul_eq_mul,Nat.cast_id] at b
    omega
  by_contra bad
  obtain ⟨B,hB,badB,_,deg⟩ := EFLCritical.critical_core G bad
  have notLow {L : Line} (low : (EFLCritical.neighbors G L).card ≤ 11) : L ∉ B := by
    intro hL
    have b := (card_le_card (neigh_mono hB L)).trans low
    have := deg L hL
    omega
  have belongs : B ⊆ S := by
    intro L hl
    have here := hB hl
    change L ∈ A ∪ C at here
    rcases mem_union.mp here with hL | hC
    · obtain ⟨lo,hi⟩ := rk L (subA hL)
      by_cases c4 : L.card = 4
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hL,c4⟩))
      have c3 : L.card = 3 := by
        by_contra ne
        exact notLow (pairSmall L hL (by omega)) hl
      obtain ⟨x,hxL,hxF⟩ := not_disjoint_iff.mp (hit L hL)
      have b := EFLReserveRows.anchored_neighbors (H := G) g hF f5 subA hit hL hxF hxL
      change _ ≤ (star A x).card - 1 + 4*(L.card-1) + _ at b
      by_cases hh : 5 ≤ (star A x).card
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
          ⟨x,mem_filter.mpr ⟨hxF,hh⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨hL,hxL⟩,c3⟩⟩))
      exfalso
      have ex := extra_small L
      have cardN : (EFLCritical.neighbors G L).card ≤ 12 := by omega
      have four : (star A x).card = 4 := by
        by_contra n4
        exact notLow (by omega) hl
      have blocker : ∃ M ∈ star A x, (EFLCritical.neighbors G M).card ≤ 11 := by
        by_cases hasPair : (rowRank A x 2).Nonempty
        · obtain ⟨M,hm⟩ := hasPair
          obtain ⟨hr,m2⟩ := mem_filter.mp hm
          exact ⟨M,hr,pairSmall M (mem_filter.mp hr).1 m2⟩
        · have noPairs : (rowRank A x 2).card = 0 := by
            by_contra hp
            exact hasPair (card_pos.mp (by omega))
          have noQuads : (rowRank A x 4).card = 0 := by
            have ⟨a,b⟩ := ar x hxF
            omega
          obtain ⟨M,hm,noMeet⟩ := row_avoids g ce unionC hxF four
          obtain ⟨mA,mx⟩ := mem_filter.mp hm
          obtain ⟨mlo,mhi⟩ := rk M (subA mA)
          have m3 : M.card = 3 := by
            have not2 : M.card ≠ 2 := fun c => by
              have hm2 : M ∈ rowRank A x 2 := mem_filter.mpr ⟨hm,c⟩
              have pos := card_pos.mpr ⟨M,hm2⟩
              omega
            have not4 : M.card ≠ 4 := fun c => by
              have hm4 : M ∈ rowRank A x 4 := mem_filter.mpr ⟨hm,c⟩
              have pos := card_pos.mpr ⟨M,hm4⟩
              omega
            omega
          have none : EFLCritical.neighbors G M \ A = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro N hn
            have hnC := extra M hn
            obtain ⟨z,hz⟩ := (mem_filter.mp (mem_sdiff.mp hn).1).2
            exact disjoint_left.mp noMeet (mem_inter.mp hz).1 (mem_biUnion.mpr ⟨N,hnC,(mem_inter.mp hz).2⟩)
          have v := EFLReserveRows.anchored_neighbors (H := G) g hF f5 subA hit mA hxF mx
          change _ ≤ (star A x).card - 1 + 4*(M.card-1) + _ at v
          rw [none,card_empty,four,m3] at v
          exact ⟨M,hm,by omega⟩
      obtain ⟨M,hm,lowM⟩ := blocker
      have gone := notLow lowM
      have ne : M ≠ L := fun e => gone (e ▸ hl)
      obtain ⟨mA,mx⟩ := mem_filter.mp hm
      have mn : M ∈ EFLCritical.neighbors G L := mem_filter.mpr
        ⟨mem_erase.mpr ⟨ne,mem_union_left _ mA⟩,⟨x,mem_inter.mpr ⟨hxL,mx⟩⟩⟩
      have smaller : EFLCritical.neighbors B L ⊆ (EFLCritical.neighbors G L).erase M := by
        intro N hn
        have hnB := (mem_erase.mp (mem_filter.mp hn).1).2
        exact mem_erase.mpr ⟨fun e => gone (e ▸ hnB),neigh_mono hB L hn⟩
      have v := card_le_card smaller
      rw [card_erase_of_mem mn] at v
      have := deg L hl
      omega
    · exact mem_union_right _ hC
  exact (not_lt_of_ge ((card_le_card belongs).trans (s9.trans (by decide)))) (EFLCritical.lt_card_of_bad B badB)

end EFL13M25TwoQuads

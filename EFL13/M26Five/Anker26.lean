module
public import EFL13.M25Two.Exterior25
@[expose] public section

namespace EFL13M26FiveQuads
open Finset EFL13Geometry EFL13M25TwoQuads
variable {Q A C : Family} {F : Line}

private theorem row_avoids (g : EFLLeeg15.Lineair Q)
    (rC : C ⊆ exterior Q F) (sc : (C.biUnion id).card ≤ 3)
    {x : Fin 13} (hx : x ∈ F) (large : 3 < (star (anchored Q F) x).card) :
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

private theorem two_anchor_triples_apart (h : EFLLeeg15.Lineair Q)
    (hF : F ∈ Q) {x y : Fin 13}
    (hx : x ∈ F) (hy : y ∈ F) (ne : x ≠ y)
    {L : Line} (hL : L ∈ rowRank (anchored Q F) x 3)
    (three : 3 ≤ (rowRank (anchored Q F) y 3).card) :
    ∃ M ∈ rowRank (anchored Q F) y 3, L ≠ M ∧ Disjoint L M := by
  have unpack {z : Fin 13} {N : Line} (hN : N ∈ rowRank (anchored Q F) z 3) :
      N ∈ Q ∧ N ≠ F ∧ z ∈ N ∧ N.card = 3 := by
    obtain ⟨hrow,n3⟩ := mem_filter.mp hN
    obtain ⟨ha,zn⟩ := mem_filter.mp hrow
    obtain ⟨he,_⟩ := mem_filter.mp ha
    obtain ⟨nf,nq⟩ := mem_erase.mp he
    exact ⟨nq,nf,zn,n3⟩
  obtain ⟨lq,lf,xl,l3⟩ := unpack hL
  have yl : y ∉ L := fun yl => lf (EFLLeeg15.uniekL h lq hF ne xl yl hx hy)
  by_contra! no
  have meets (M : Line) (hm : M ∈ rowRank (anchored Q F) y 3) : ∃ z, z ∈ L ∧ z ∈ M := by
    have different : L ≠ M := fun eq => yl (eq ▸ (unpack hm).2.2.1)
    exact not_disjoint_iff.mp (no M hm different)
  choose! w hw using meets
  have inj : (rowRank (anchored Q F) y 3).card ≤ (L.erase x).card := by
    apply card_le_card_of_injOn w
    · intro M hm
      obtain ⟨mq,mf,ym,_⟩ := unpack hm
      have wx : w M ≠ x := fun e => mf (EFLLeeg15.uniekL h mq hF ne (e ▸ (hw M hm).2) ym hx hy)
      exact mem_erase.mpr ⟨wx,(hw M hm).1⟩
    · intro M hm N hn e
      obtain ⟨mq,_,ym,_⟩ := unpack hm
      obtain ⟨nq,_,yn,_⟩ := unpack hn
      have ny : w M ≠ y := fun eq => yl (eq ▸ (hw M hm).1)
      exact EFLLeeg15.uniekL h mq nq ny (hw M hm).2 ym (e ▸ (hw N hn).2) yn
  rw [card_erase_of_mem xl,l3] at inj
  omega

/-- The anchored rows can absorb one exterior triple with the two relevant quad
counts and their pair budgets. -/
theorem anchored_plus26 (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (budget : ((atRank (anchored Q F) 4).card = 4 ∧
        (atRank (anchored Q F) 2).card ≤ 10 ∧ C.card = 0) ∨
      ((atRank (anchored Q F) 4).card = 5 ∧ (atRank (anchored Q F) 2).card ≤ 11))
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
  let nQ := (atRank A 4).card
  let hQ := ∑ x ∈ high, (rowRank A x 4).card
  let hT := ∑ x ∈ high, (rowRank A x 3).card
  let nP := (atRank A 2).card
  change (nQ = 4 ∧ nP ≤ 10 ∧ C.card = 0) ∨ (nQ = 5 ∧ nP ≤ 11) at budget
  have highSub : high ⊆ F := filter_subset _ _
  have row_bound (x : Fin 13) (hx : x ∈ high) :
      2 + (rowRank A x 4).card ≤ (rowRank A x 2).card ∧
      (rowRank A x 3).card + 2 * (rowRank A x 4).card ≤ 3 := by
    obtain ⟨hxF,hx5⟩ := mem_filter.mp hx
    obtain ⟨a,b⟩ := ar x hxF
    omega
  have hp_bound : 2 * high.card + hQ ≤ nP := by
    have b := sum_le_sum (s := high) (fun x hx => (row_bound x hx).1)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at b
    change _ + hQ ≤ _ at b
    have sub := sum_le_sum_of_subset_of_nonneg highSub
      (f := fun x => (rowRank A x 2).card) (fun _ _ _ => Nat.zero_le _)
    have total : ∑ x ∈ F, (rowRank A x 2).card = nP := anchored_rank_sum g.linear hF 2
    omega
  have ht_bound : hT + 2*hQ ≤ 3*high.card := by
    have b := sum_le_sum (s := high) (fun x hx => (row_bound x hx).2)
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at b
    change hT+2*hQ ≤ high.card*3 at b
    omega
  have free_quad : nQ ≤ hQ + 2*(5-high.card) := by
    have dis : Disjoint high (F \ high) :=
      disjoint_left.mpr (fun x h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)
    have union : high ∪ (F \ high) = F := by
      ext x
      simp only [mem_union,mem_sdiff]
      have hx : x ∈ high → x ∈ F := fun h => highSub h
      tauto
    have eq := sum_union dis (f := fun x => (rowRank A x 4).card)
    rw [union,anchored_rank_sum g.linear hF] at eq
    have bd : ∑ x ∈ F \ high, (rowRank A x 4).card ≤ ∑ _x ∈ F \ high, 2 := by
      apply sum_le_sum
      intro x hx
      have b := (ar x (mem_sdiff.mp hx).1).2
      omega
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_sdiff_of_subset highSub,f5] at bd
    change nQ = hQ + _ at eq
    omega
  have hcard : high.card ≤ 5 := (card_le_card highSub).trans f5.le
  let S := (atRank A 4 ∪ high.biUnion (fun x => rowRank A x 3)) ∪ C
  have s_bound : S.card ≤ nQ + hT + C.card := by
    have h := (card_union_le (atRank A 4) (high.biUnion (fun x => rowRank A x 3))).trans
      (Nat.add_le_add_left (card_biUnion_le (s := high) (t := fun x => rowRank A x 3)) nQ)
    have b := card_union_le (atRank A 4 ∪ high.biUnion (fun x => rowRank A x 3)) C
    change S.card ≤ _ at b
    exact b.trans (Nat.add_le_add_right h _)
  have few : S.card ≤ 13 := by omega
  have miss (big : S.card = 13) : ∃ L ∈ S, ∃ M ∈ S, L ≠ M ∧ Disjoint L M := by
    have h3 : high.card = 3 := by omega
    have one : hQ ≤ 1 := by omega
    have score : hT + 2*hQ = 9 := by omega
    have each (x : Fin 13) (hx : x ∈ high) :
        (rowRank A x 3).card + 2*(rowRank A x 4).card = 3 := by
      let f (z : Fin 13) := (rowRank A z 3).card + 2*(rowRank A z 4).card
      have total : ∑ z ∈ high, f z = 9 := by
        simp only [f,sum_add_distrib,← mul_sum]
        exact score
      have e := sum_erase_add high f hx
      rw [total] at e
      have b : ∑ z ∈ high.erase x, f z ≤ ∑ _z ∈ high.erase x, 3 :=
        sum_le_sum (fun z hz => (row_bound z (mem_erase.mp hz).2).2)
      rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hx,h3] at b
      have upper : f x ≤ 3 := (row_bound x hx).2
      change f x = 3
      omega
    let P := high.filter (fun x => (rowRank A x 4).card = 0)
    have rem := card_filter_add_card_filter_not (s := high) (p := fun x => (rowRank A x 4).card = 0)
    have little : (high.filter (fun x => ¬ (rowRank A x 4).card = 0)).card ≤ 1 := by
      let Z := high.filter (fun x => ¬ (rowRank A x 4).card = 0)
      have lo : ∑ _x ∈ Z, 1 ≤ ∑ x ∈ Z, (rowRank A x 4).card := by
        apply sum_le_sum
        intro x hx
        have := (mem_filter.mp hx).2
        omega
      rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at lo
      have upper := sum_le_sum_of_subset_of_nonneg (filter_subset (fun x => (rowRank A x 4).card ≠ 0) high)
        (f := fun x => (rowRank A x 4).card) (fun _ _ _ => Nat.zero_le _)
      change (∑ x ∈ Z, (rowRank A x 4).card) ≤ hQ at upper
      exact lo.trans (upper.trans one)
    have two : 1 < P.card := by
      change P.card + _ = _ at rem
      omega
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
    obtain ⟨xh,xq⟩ := mem_filter.mp hx
    obtain ⟨yh,yq⟩ := mem_filter.mp hy
    have cx := each x xh
    have cy := each y yh
    obtain ⟨L,hL⟩ := card_pos.mp (show 0 < (rowRank A x 3).card by omega)
    have largeY : 3 ≤ (rowRank A y 3).card := by omega
    obtain ⟨M,hM,hn,dis⟩ := two_anchor_triples_apart g hF (highSub xh) (highSub yh) ne hL largeY
    exact ⟨L, mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨x,xh,hL⟩)),
      M,mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨y,yh,hM⟩)),hn,dis⟩
  have extra (L : Line) : (EFLCritical.neighbors G L \ A) ⊆ C := by
    intro M hM
    obtain ⟨n,na⟩ := mem_sdiff.mp hM
    have hG := (mem_erase.mp (mem_filter.mp n).1).2
    change M ∈ A ∪ C at hG
    exact (mem_union.mp hG).resolve_left na
  have extra_small (L : Line) : (EFLCritical.neighbors G L \ A).card ≤ 1 :=
    (card_le_card (extra L)).trans small
  have pairSmall (L : Line) (hL : L ∈ A) (l2 : L.card = 2)
      {x : Fin 13} (hxF : x ∈ F) (hxL : x ∈ L) (row7 : (star A x).card ≤ 7) :
      (EFLCritical.neighbors G L).card ≤ 11 := by
    have b := EFLReserveRows.anchored_neighbors (H := G) g hF f5 subA hit hL hxF hxL
    change _ ≤ (star A x).card - 1 + 4*(L.card-1) + _ at b
    have := extra_small L
    omega
  have unionC : (C.biUnion id).card ≤ 3 := by
    have b := card_biUnion_le (s := C) (t := id)
    have eq : ∑ L ∈ C, (id L).card = ∑ _L ∈ C, 3 :=
      sum_congr rfl (fun L hl => three L hl)
    rw [eq,sum_const,nsmul_eq_mul,Nat.cast_id] at b
    omega
  have avoids {L : Line} (noMeet : Disjoint L (C.biUnion id)) :
      EFLCritical.neighbors G L \ A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro N hn
    have hnC := extra L hn
    obtain ⟨z,hz⟩ := (mem_filter.mp (mem_sdiff.mp hn).1).2
    exact disjoint_left.mp noMeet (mem_inter.mp hz).1 (mem_biUnion.mpr ⟨N,hnC,(mem_inter.mp hz).2⟩)
  by_contra bad
  obtain ⟨B,hB,badB,_,deg⟩ := EFLCritical.critical_core G bad
  have notLow {L : Line} (low : (EFLCritical.neighbors G L).card ≤ 11) : L ∉ B := by
    intro hL
    have b := (card_le_card (neigh_mono hB L)).trans low
    have := deg L hL
    omega
  have loses {L M : Line} (hL : L ∈ B) (hl : (EFLCritical.neighbors G L).card ≤ 12)
      (hm : M ∈ A) (low : (EFLCritical.neighbors G M).card ≤ 11) (meet : (L ∩ M).Nonempty) : False := by
    have gone := notLow low
    have ne : M ≠ L := fun e => gone (e ▸ hL)
    have mn : M ∈ EFLCritical.neighbors G L := mem_filter.mpr
      ⟨mem_erase.mpr ⟨ne,mem_union_left _ hm⟩,meet⟩
    have smaller : EFLCritical.neighbors B L ⊆ (EFLCritical.neighbors G L).erase M := by
      intro N hn
      have hnB := (mem_erase.mp (mem_filter.mp hn).1).2
      exact mem_erase.mpr ⟨fun e => gone (e ▸ hnB),neigh_mono hB L hn⟩
    have v := card_le_card smaller
    rw [card_erase_of_mem mn] at v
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
      obtain ⟨x,hxL,hxF⟩ := not_disjoint_iff.mp (hit L hL)
      have gL := EFLReserveRows.anchored_neighbors (H := G) g hF f5 subA hit hL hxF hxL
      change _ ≤ (star A x).card - 1 + 4*(L.card-1) + _ at gL
      have ex := extra_small L
      have ⟨ar₁,ar₂⟩ := ar x hxF
      have elim2 (c2 : L.card = 2) : False := by
        by_cases le7 : (star A x).card ≤ 7
        · exact notLow (pairSmall L hL c2 hxF hxL le7) hl
        have d8 : (star A x).card = 8 := by omega
        have p8 : (rowRank A x 2).card = (star A x).card := by omega
        have pAll : rowRank A x 2 = star A x :=
          eq_of_subset_of_card_le (filter_subset _ _) p8.ge
        have bigRow : 3 < (star A x).card := by omega
        obtain ⟨M,hm,apart⟩ := row_avoids g ce unionC hxF bigRow
        have m2 : M.card = 2 := by
          have inP : M ∈ rowRank A x 2 := by rwa [pAll]
          exact (mem_filter.mp inP).2
        obtain ⟨mA,mx⟩ := mem_filter.mp hm
        have v := EFLReserveRows.anchored_neighbors (H := G) g hF f5 subA hit mA hxF mx
        change _ ≤ (star A x).card - 1 + 4*(M.card-1) + _ at v
        rw [avoids apart,card_empty,d8,m2] at v
        exact loses hl (by omega) mA (by omega) ⟨x,mem_inter.mpr ⟨hxL,mx⟩⟩
      have c3 : L.card = 3 := by
        by_contra ne
        exact elim2 (by omega)
      by_cases hh : 5 ≤ (star A x).card
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
          ⟨x,mem_filter.mpr ⟨hxF,hh⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨hL,hxL⟩,c3⟩⟩))
      exfalso
      have cardN : (EFLCritical.neighbors G L).card ≤ 12 := by omega
      have four : (star A x).card = 4 := by
        by_contra n4
        exact notLow (by omega) hl
      have blocker : ∃ M ∈ star A x, (EFLCritical.neighbors G M).card ≤ 11 := by
        by_cases hasPair : (rowRank A x 2).Nonempty
        · obtain ⟨M,hm⟩ := hasPair
          obtain ⟨hr,m2⟩ := mem_filter.mp hm
          obtain ⟨mA,mx⟩ := mem_filter.mp hr
          exact ⟨M,hr,pairSmall M mA m2 hxF mx (by omega)⟩
        · have noPairs : (rowRank A x 2).card = 0 := by
            by_contra hp
            exact hasPair (card_pos.mp (by omega))
          have noQuads : (rowRank A x 4).card = 0 := by omega
          have bigRow : 3 < (star A x).card := by omega
          obtain ⟨M,hm,noMeet⟩ := row_avoids g ce unionC hxF bigRow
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
          have v := EFLReserveRows.anchored_neighbors (H := G) g hF f5 subA hit mA hxF mx
          change _ ≤ (star A x).card - 1 + 4*(M.card-1) + _ at v
          rw [avoids noMeet,card_empty,four,m3] at v
          exact ⟨M,hm,by omega⟩
      obtain ⟨M,hm,lowM⟩ := blocker
      obtain ⟨mA,mx⟩ := mem_filter.mp hm
      exact loses hl cardN mA lowM ⟨x,mem_inter.mpr ⟨hxL,mx⟩⟩
    · exact mem_union_right _ hC
  have large := EFLCritical.lt_card_of_bad B badB
  have bound := card_le_card belongs
  have eS : S.card = 13 := by omega
  have eq : B = S := eq_of_subset_of_card_le belongs (by omega)
  obtain ⟨L, hL, M, hM, ne, apart⟩ := miss eS
  subst B
  have wrong : EFLCritical.neighbors S L ⊆ (S.erase L).erase M := by
    intro U hU
    obtain ⟨um, hit⟩ := mem_filter.mp hU
    refine mem_erase.mpr ⟨?_, um⟩
    intro same
    subst U
    obtain ⟨x, hx⟩ := hit
    exact disjoint_left.mp apart (mem_inter.mp hx).1 (mem_inter.mp hx).2
  have m : M ∈ S.erase L := mem_erase.mpr ⟨ne.symm,hM⟩
  have b := card_le_card wrong
  rw [card_erase_of_mem m,card_erase_of_mem hL,eS] at b
  have := deg L hL
  omega

end EFL13M26FiveQuads

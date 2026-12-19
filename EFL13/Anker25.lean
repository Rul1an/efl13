module
public import EFL13.BuitenGewicht24
public import EFL13.ReservePeel
public import EFL13.AnkerBuren
@[expose] public section

namespace EFL13M25
open Finset EFL13Geometry
variable {Q A : Family} {F : Line}

private abbrev star := m24_star

namespace EflAux0000
abbrev atRank := m24_atRank
end EflAux0000
open EflAux0000 (atRank)
private abbrev rowRank := m24_rowRank
namespace EflAux0000
abbrev anchored := m24_anchored

end EflAux0000
open EflAux0000 (anchored)
private theorem anchored_sum (lin : Linear Q) (hF : F ∈ Q) (w : Line → Nat) :
    (∑ x ∈ F, ∑ L ∈ star (anchored Q F) x, w L) = ∑ L ∈ anchored Q F, w L := by
  have swap : (∑ x ∈ F, ∑ L ∈ star (anchored Q F) x, w L) =
      ∑ L ∈ anchored Q F, (F ∩ L).card * w L := by
    simp only [m24_star,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun L _ => ?_)
    rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,Nat.cast_id]
  rw [swap]
  refine sum_congr rfl (fun L hL => ?_)
  obtain ⟨hL,meet⟩ := mem_filter.mp hL
  obtain ⟨hne,hQ⟩ := mem_erase.mp hL
  have le := lin F hF L hQ hne.symm
  obtain ⟨x,hxL,hxF⟩ := not_disjoint_iff.mp meet
  have pos := card_pos.mpr ⟨x,mem_inter.mpr ⟨hxF,hxL⟩⟩
  have eq : (F ∩ L).card = 1 := by omega
  rw [eq,one_mul]

private theorem rowRank_sum (lin : Linear Q) (hF : F ∈ Q) (k : Nat) :
    (∑ x ∈ F, (rowRank (anchored Q F) x k).card) = (atRank (anchored Q F) k).card := by
  have eq (S : Family) :
      (atRank S k).card = ∑ L ∈ S, (if L.card = k then 1 else 0) := by
    rw [← sum_filter]
    simp [m24_atRank]
  simp only [m24_rowRank,eq]
  exact anchored_sum lin hF _

private theorem atRank_le (sub : A ⊆ Q) (k : Nat) : (atRank A k).card ≤ count Q k := by
  apply card_le_card
  intro L hL
  obtain ⟨ma,ca⟩ := mem_filter.mp hL
  exact mem_filter.mpr ⟨sub ma,ca⟩

private theorem colour_of_almost_clique {H S : Family}
    (few : S.card ≤ 13)
    (miss : S.card = 13 → ∃ L ∈ S, ∃ M ∈ S, L ≠ M ∧ Disjoint L M)
    (hard : ∀ L ∈ H, 12 ≤ (EFLCritical.neighbors H L).card → L ∈ S) :
    EFLCritical.Colorable H 12 := by
  by_contra bad
  obtain ⟨B, sub, badB, _, deg⟩ := EFLCritical.critical_core H bad
  have inside : B ⊆ S := by
    intro L hl
    have incl : EFLCritical.neighbors B L ⊆ EFLCritical.neighbors H L := by
      intro A ha
      obtain ⟨m,hit⟩ := mem_filter.mp ha
      obtain ⟨ne,hA⟩ := mem_erase.mp m
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,sub hA⟩,hit⟩
    exact hard L (sub hl) ((deg L hl).trans (card_le_card incl))
  have large := EFLCritical.lt_card_of_bad B badB
  have hcard : S.card = 13 := by have := card_le_card inside; omega
  have eq : B = S := eq_of_subset_of_card_le inside (by omega)
  obtain ⟨L, hL, M, hM, ne, apart⟩ := miss hcard
  subst B
  have small : EFLCritical.neighbors S L ⊆ (S.erase L).erase M := by
    intro U hU
    obtain ⟨um, hit⟩ := mem_filter.mp hU
    refine mem_erase.mpr ⟨?_, um⟩
    intro same
    subst U
    obtain ⟨x, hx⟩ := hit
    exact disjoint_left.mp apart (mem_inter.mp hx).1 (mem_inter.mp hx).2
  have m : M ∈ S.erase L := mem_erase.mpr ⟨ne.symm,hM⟩
  have b := card_le_card small
  rw [card_erase_of_mem m, card_erase_of_mem hL, hcard] at b
  have := deg L hL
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

theorem anchored_colorable12 (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (cF : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (p8 : count Q 2 ≤ 8) (qmin : 3 ≤ (atRank (anchored Q F) 4).card)
    (qmax : (atRank (anchored Q F) 4).card ≤ 4) :
    EFLCritical.Colorable (anchored Q F) 12 := by
  let A := anchored Q F
  have subA : A ⊆ Q.erase F := filter_subset _ _
  have subAQ : A ⊆ Q := subA.trans (erase_subset _ _)
  have lin := g.linear
  have hit (L : Line) (hL : L ∈ A) : ¬ Disjoint L F := (mem_filter.mp hL).2
  let high := F.filter (fun x => 5 ≤ (star A x).card)
  have ar (x : Fin 13) (hx : x ∈ F) :
      (star A x).card = (rowRank A x 2).card + (rowRank A x 3).card + (rowRank A x 4).card ∧
      (rowRank A x 2).card + 2*(rowRank A x 3).card + 3*(rowRank A x 4).card = 8 :=
    m24_row_arithmetic g hF cF rk hx
  -- A high row costs at least two pairs plus one per quad. Its triples
  -- cost at least two cross pairs and its quads three.
  have high_bounds (x : Fin 13) (hx : x ∈ high) :
      2 + (rowRank A x 4).card ≤ (rowRank A x 2).card ∧
      (rowRank A x 3).card + 2 * (rowRank A x 4).card ≤ 3 := by
    obtain ⟨hxF,hx5⟩ := mem_filter.mp hx
    obtain ⟨a,b⟩ := ar x hxF
    omega
  let nQ := (atRank A 4).card
  let hQ := ∑ x ∈ high, (rowRank A x 4).card
  let hT := ∑ x ∈ high, (rowRank A x 3).card
  have highSub : high ⊆ F := filter_subset _ _
  have qa_max : nQ ≤ 4 := qmax
  have qa_min : 3 ≤ nQ := qmin
  have hp_bound : 2 * high.card + hQ ≤ 8 := by
    have b := sum_le_sum (s := high) (fun x hx => (high_bounds x hx).1)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at b
    change _ + hQ ≤ _ at b
    have sub := sum_le_sum_of_subset_of_nonneg highSub
      (f := fun x => (rowRank A x 2).card) (fun _ _ _ => Nat.zero_le _)
    have total : ∑ x ∈ F, (rowRank A x 2).card ≤ 8 := by
      rw [rowRank_sum lin hF]
      exact (atRank_le subAQ 2).trans p8
    omega
  have ht_bound : hT + 2 * hQ ≤ 3 * high.card := by
    have b := sum_le_sum (s := high) (fun x hx => (high_bounds x hx).2)
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id] at b
    change hT + 2 * hQ ≤ high.card * 3 at b
    omega
  have free_quad : nQ ≤ hQ + 2 * (5 - high.card) := by
    have dis : Disjoint high (F \ high) :=
      disjoint_left.mpr (fun x h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)
    have union : high ∪ (F \ high) = F := by
      ext x
      simp only [mem_union,mem_sdiff]
      have hx : x ∈ high → x ∈ F := fun h => highSub h
      tauto
    have eq := sum_union dis (f := fun x => (rowRank A x 4).card)
    rw [union, rowRank_sum lin hF] at eq
    have bd : ∑ x ∈ F \ high, (rowRank A x 4).card ≤ ∑ _x ∈ F \ high, 2 := by
      apply sum_le_sum
      intro x hx
      have b := (ar x (mem_sdiff.mp hx).1).2
      omega
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_sdiff_of_subset highSub,cF] at bd
    change nQ = hQ + _ at eq
    omega
  have hcard : high.card ≤ 5 := (card_le_card highSub).trans cF.le
  have max_row (x : Fin 13) (hx : x ∈ F) : (star A x).card ≤ 8 := by
    obtain ⟨a,b⟩ := ar x hx
    omega
  let S := atRank A 4 ∪ high.biUnion (fun x => rowRank A x 3)
  have s_bound : S.card ≤ nQ + hT := (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
  have high_three : high.card ≤ 3 := by omega
  have few : S.card ≤ 13 := by omega
  have miss (big : S.card = 13) : ∃ L ∈ S, ∃ M ∈ S, L ≠ M ∧ Disjoint L M := by
    have three : high.card = 3 := by omega
    have nine : hT = 9 := by omega
    have all (x : Fin 13) (hx : x ∈ high) : (rowRank A x 3).card = 3 := by
      have eq := sum_erase_add high (fun a => (rowRank A a 3).card) hx
      have b : ∑ a ∈ high.erase x, (rowRank A a 3).card ≤ ∑ _a ∈ high.erase x, 3 := by
        apply sum_le_sum
        intro a ha
        have this := (high_bounds a (mem_erase.mp ha).2).2
        omega
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem hx,three] at b
      have c := (high_bounds x hx).2
      change _ + _ = hT at eq
      omega
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < high.card by omega)
    obtain ⟨L,hL⟩ := card_pos.mp (show 0 < (rowRank A x 3).card by rw [all x hx]; decide)
    obtain ⟨M,hM,hn,dis⟩ := two_anchor_triples_apart g hF (highSub hx) (highSub hy) ne hL (by rw [all y hy])
    exact ⟨L,mem_union_right _ (mem_biUnion.mpr ⟨x,hx,hL⟩),
      M,mem_union_right _ (mem_biUnion.mpr ⟨y,hy,hM⟩),hn,dis⟩
  have colorA : EFLCritical.Colorable A 12 := by
    apply colour_of_almost_clique few miss
    intro L hL deg
    obtain ⟨lo,hi⟩ := rk L (subA hL)
    by_cases c4 : L.card = 4
    · exact mem_union_left _ (mem_filter.mpr ⟨hL,c4⟩)
    obtain ⟨x,hxL,hxF⟩ := not_disjoint_iff.mp (hit L hL)
    have d := EFLReserveRows.anchored_neighbors (H := A) g hF cF subA hit hL hxF hxL
    have no : (EFLCritical.neighbors A L \ A) = ∅ := by
      apply sdiff_eq_empty_iff_subset.mpr
      exact fun M hM => (mem_erase.mp (mem_filter.mp hM).1).2
    rw [no,card_empty,add_zero] at d
    change (EFLCritical.neighbors A L).card ≤ (star A x).card - 1 + 4*(L.card-1) at d
    have mx := max_row x hxF
    have c3 : L.card = 3 := by omega
    have hh : x ∈ high := mem_filter.mpr ⟨hxF,by omega⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,hh,mem_filter.mpr ⟨mem_filter.mpr ⟨hL,hxL⟩,c3⟩⟩)
  exact colorA

end EFL13M25

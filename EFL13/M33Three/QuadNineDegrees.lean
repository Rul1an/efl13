module
public import EFL13.M33Three.QuadNineHigh
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 2600000
variable {F : Finset Line} {L M : Line}
theorem Quad.coreInfo (S : Quad F L) (h : M ∈ Vacancy.core F L) : M ∈ F ∧ M ≠ L := by
  rcases mem_union.mp h with l|r
  · exact ⟨(mem_filter.mp l).1,(mem_filter.mp l).2.1⟩
  exact ⟨(mem_filter.mp r).1,fun e => by
    have d := (mem_filter.mp r).2
    subst M
    have : L = ∅ := disjoint_self.mp d
    have z := S.four
    simp [this] at z⟩

theorem Quad.degree (S : Quad F L) (x : Point) (hx : x ∈ outside L) :
    deg (Vacancy.core F L) x + deg (outer F L) x ≤ 8 := by
  let T := thru (Vacancy.core F L) x
  let R (M : Line) := (M \ L).erase x
  have dis : (↑T : Set Line).PairwiseDisjoint R := by
    intro M h N k ne
    obtain ⟨m,xm⟩ := mem_thru.mp h
    obtain ⟨n,xn⟩ := mem_thru.mp k
    apply disjoint_left.mpr
    intro y ym yn
    exact ne (S.g.eq (S.coreInfo m).1 (S.coreInfo n).1 (mem_erase.mp ym).1.symm
      xm (mem_sdiff.mp (mem_erase.mp ym).2).1 xn (mem_sdiff.mp (mem_erase.mp yn).2).1)
  have sub : T.biUnion R ⊆ (outside L).erase x := by
    intro y h
    obtain ⟨_,_,a⟩ := mem_biUnion.mp h
    exact mem_erase.mpr ⟨(mem_erase.mp a).1,
      mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp (mem_erase.mp a).2).2⟩⟩
  have le := card_le_card sub
  rw [card_biUnion dis,card_erase_of_mem hx,S.nine] at le
  have low : (∑ M ∈ T, (1 + if M ∈ outer F L then 1 else 0)) ≤ ∑ M ∈ T, (R M).card := by
    apply sum_le_sum
    intro M h
    obtain ⟨m,xm⟩ := mem_thru.mp h
    have large := two_sdiff S.g m
    unfold R
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨xm,(mem_sdiff.mp hx).2⟩ : x ∈ M \ L)]
    split
    · next q => rw [out_sdiff (mem_filter.mp q).1,(mem_filter.mp q).2]
    · omega
  have eq : T.filter (· ∈ outer F L) = thru (outer F L) x := by
    ext M
    simp only [mem_filter,mem_thru,T]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨mem_union_right _ (mem_filter.mp h.1).1,h.2⟩,h.1⟩⟩
  have v := low.trans le
  rw [sum_add_distrib] at v
  change T.card + (thru (outer F L) x).card ≤ 8
  rw [← sum_filter,eq] at v
  simpa using v


theorem Quad.rightLower (S : Quad F L) (x : Point) (hx : x ∈ outside L) :
    4 ≤ BKW.degR (E F L) x + deg (Anc F L) x := by
  let A := L.filter (fun a => ({a,x} : Line) ∈ F)
  let B := (thru (Anc F L) x).image (fun M => pick (M ∩ L))
  have sub : L ⊆ A ∪ B := by
    intro a ha
    by_cases h : x ∈ support (pairsAt F L a)
    · obtain ⟨e,he,xe⟩ := mem_biUnion.mp h
      obtain ⟨N,m,rfl⟩ := mem_image.mp he
      obtain ⟨n,i⟩ := mem_thru.mp m
      have eq : ({a} : Line) = N ∩ L := eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨i,ha⟩)) (by rw [(S.anc n).2.1,card_singleton])
      exact mem_union_right _ (mem_image.mpr
        ⟨N,mem_thru.mpr ⟨n,(mem_sdiff.mp xe).1⟩,by rw [← eq,pick_singleton]⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,(mem_E.mp (S.spoke ha hx h)).2.2⟩)
  rw [degR_eq (mem_sdiff.mp hx).2,← S.four]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem Quad.outerTwo (S : Quad F L) (cap : ExtCapacity F L) (x : Point) :
    deg (outer F L) x ≤ 2 := by
  by_contra! h
  obtain ⟨M,hm⟩ := card_pos.mp (show 0 < (thru (outer F L) x).card from lt_trans (by decide : 0 < 2) h)
  obtain ⟨m,xm⟩ := mem_thru.mp hm
  have hx : x ∈ outside L := mem_sdiff.mpr ⟨mem_univ _,fun xl =>
    disjoint_left.mp (mem_filter.mp (mem_filter.mp m).1).2 xm xl⟩
  have left := S.rightLower x hx
  have degBound := S.degree x hx
  have both : deg (Anc F L) x + deg (outer F L) x ≤ deg (Vacancy.core F L) x := by
    unfold deg
    have d : Disjoint (thru (Anc F L) x) (thru (outer F L) x) :=
      disjoint_filter_filter (anc_disjoint_out.mono_right (filter_subset _ _))
    rw [← card_union_of_disjoint d]
    apply card_le_card
    intro N n
    rcases mem_union.mp n with a|b
    · exact mem_thru.mpr ⟨mem_union_left _ (mem_thru.mp a).1,(mem_thru.mp a).2⟩
    · exact mem_thru.mpr ⟨mem_union_right _ (mem_filter.mp (mem_thru.mp b).1).1,(mem_thru.mp b).2⟩
  have pos : 0 < BKW.degR (E F L) x := by omega
  obtain ⟨e,he⟩ := card_pos.mp pos
  obtain ⟨mem,eq⟩ := mem_filter.mp he
  have c := cap e mem
  rw [eq] at c
  change max _ (BKW.degR (E F L) x) + deg (outer F L) x ≤ 4 at c
  omega
end EFL13M33Three.QuadNine

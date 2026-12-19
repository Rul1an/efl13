module
public import EFL13.M33Three.FiveVacancyPool
public import EFL13.LLExt

@[expose] public section

namespace EFL13M33Three.Vacancy
open Finset LL
variable {F : Finset Line} {L M : Line}

structure Scene (F : Finset Line) (L : Line) : Prop where
  g : Space F
  hl : L ∈ F
  five : L.card = 5
  cap : ∀ M ∈ F, M ≠ L → M.card ≤ 3
  many : 14 ≤ EFL13Geometry.count F 3

def outer (F : Finset Line) (L : Line) := (Out F L).filter (fun M => M.card = 3)
def core (F : Finset Line) (L : Line) := Anc F L ∪ Out F L
abbrev ext (L : Line) : Line := univ \ L
def deg (F : Finset Line) (x : Point) := (thru F x).card

theorem Scene.eight (S : Scene F L) : (ext L).card = 8 := by
  unfold ext
  rw [card_sdiff_of_subset (subset_univ L),card_univ,Fintype.card_fin,S.five]

theorem Scene.anc (S : Scene F L) (h : M ∈ Anc F L) :
    M.card=3 ∧ (M ∩ L).card=1 ∧ (M \ L).card=2 := by
  obtain ⟨m,ne,d,t⟩ := mem_filter.mp h
  have one := meet_le S.g S.hl m ne
  have lower : (M ∩ L).card ≠ 0 := fun eq => d
    (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp eq))
  have sz := S.cap M m ne
  have eq := card_sdiff_add_card_inter M L
  omega

theorem Scene.total (S : Scene F L) :
    14 ≤ (Anc F L).card + (outer F L).card := by
  have d : Disjoint (Anc F L) (outer F L) :=
    anc_disjoint_out.mono_right (filter_subset _ _)
  rw [← card_union_of_disjoint d]
  apply S.many.trans
  apply card_le_card
  intro M hm
  obtain ⟨m,sz⟩ := mem_filter.mp hm
  by_cases dis : Disjoint M L
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨m,dis⟩,sz⟩)
  have ne : M ≠ L := by rintro rfl; have := S.five; omega
  have one := meet_le S.g S.hl m ne
  have c := card_sdiff_add_card_inter M L
  exact mem_union_left _ (mem_filter.mpr ⟨m,ne,dis,by omega⟩)

theorem doubleCount (B : Finset Line) (A : Line) (n : ℕ)
    (size : ∀ M ∈ B, (M ∩ A).card = n) :
    (∑ x ∈ A, deg B x) = n*B.card := by
  calc
    _ = ∑ x ∈ A, ∑ M ∈ B, if x ∈ M then 1 else 0 := by
      simp [deg,thru]
    _ = ∑ M ∈ B, (M ∩ A).card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro M _
      have eq : A.filter (· ∈ M) = M ∩ A := by ext x; simp [and_comm]
      rw [← sum_filter,eq]
      simp
    _ = ∑ _M ∈ B, n := sum_congr rfl size
    _ = _ := by simp [mul_comm]

theorem Scene.dsum (S : Scene F L) :
    (∑ x ∈ ext L, deg (Anc F L) x) = 2*(Anc F L).card ∧
    (∑ x ∈ ext L, deg (outer F L) x) = 3*(outer F L).card ∧
    (∑ a ∈ L, r F L a) = (Anc F L).card := by
  have eq (M : Line) : M ∩ ext L = M \ L := by ext x; simp [ext]
  refine ⟨doubleCount _ _ _ (fun M hm => by rw [eq]; exact (S.anc hm).2.2),
    doubleCount _ _ _ (fun M hm => ?_),?_⟩
  · rw [eq,out_sdiff (mem_filter.mp hm).1]
    exact (mem_filter.mp hm).2
  · simpa only [one_mul,deg,r] using doubleCount (Anc F L) L 1
      (fun _ hm => (S.anc hm).2.1)

theorem Scene.coreInfo (S : Scene F L) (h : M ∈ core F L) : M ∈ F ∧ M ≠ L := by
  rcases mem_union.mp h with l|r
  · exact ⟨(mem_filter.mp l).1,(mem_filter.mp l).2.1⟩
  exact ⟨(mem_filter.mp r).1,fun e => by
    have d := (mem_filter.mp r).2
    subst M
    have : L = ∅ := disjoint_self.mp d
    have z := S.five
    simp [this] at z⟩

theorem Scene.degree (S : Scene F L) (x : Point) (hx : x ∈ ext L) :
    deg (core F L) x + deg (outer F L) x ≤ 7 := by
  let T := thru (core F L) x
  let R (M : Line) := (M \ L).erase x
  have dis : (↑T : Set Line).PairwiseDisjoint R := by
    intro M h N k ne
    obtain ⟨m,xm⟩ := mem_thru.mp h
    obtain ⟨n,xn⟩ := mem_thru.mp k
    apply disjoint_left.mpr
    intro y ym yn
    exact ne (S.g.eq (S.coreInfo m).1 (S.coreInfo n).1 (mem_erase.mp ym).1.symm
      xm (mem_sdiff.mp (mem_erase.mp ym).2).1 xn (mem_sdiff.mp (mem_erase.mp yn).2).1)
  have sub : T.biUnion R ⊆ (ext L).erase x := by
    intro y h
    obtain ⟨_,_,a⟩ := mem_biUnion.mp h
    exact mem_erase.mpr ⟨(mem_erase.mp a).1,
      mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp (mem_erase.mp a).2).2⟩⟩
  have le := card_le_card sub
  rw [card_biUnion dis,card_erase_of_mem hx,S.eight] at le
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
  change T.card + (thru (outer F L) x).card ≤ 7
  rw [← sum_filter,eq] at v
  simpa using v

end EFL13M33Three.Vacancy

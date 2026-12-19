module
public import EFL13.M33Three.FiveVacancyTarget

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset LL
variable {F : Finset Line} {L M : Line}

structure Sparse (F : Finset Line) (L : Line) : Prop where
  g : Space F
  hl : L ∈ F
  five : L.card = 5
  cap : ∀ M ∈ F, M ≠ L → M.card ≤ 3

theorem Sparse.eight (S : Sparse F L) : (ext L).card = 8 := by
  unfold ext
  rw [card_sdiff_of_subset (subset_univ L),card_univ,Fintype.card_fin,S.five]

theorem Sparse.anc (S : Sparse F L) (h : M ∈ Anc F L) :
    M.card=3 ∧ (M ∩ L).card=1 ∧ (M \ L).card=2 := by
  obtain ⟨m,ne,d,t⟩ := mem_filter.mp h
  have one := meet_le S.g S.hl m ne
  have lower : (M ∩ L).card ≠ 0 := fun eq => d
    (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp eq))
  have sz := S.cap M m ne
  have eq := card_sdiff_add_card_inter M L
  omega

theorem Sparse.dsum (S : Sparse F L) :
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

theorem Sparse.coreInfo (S : Sparse F L) (h : M ∈ core F L) : M ∈ F ∧ M ≠ L := by
  rcases mem_union.mp h with l|r
  · exact ⟨(mem_filter.mp l).1,(mem_filter.mp l).2.1⟩
  exact ⟨(mem_filter.mp r).1,fun e => by
    have d := (mem_filter.mp r).2
    subst M
    have : L = ∅ := disjoint_self.mp d
    have z := S.five
    simp [this] at z⟩

theorem Sparse.degree (S : Sparse F L) (x : Point) (hx : x ∈ ext L) :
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

theorem Sparse.load (S : Sparse F L) (x : Point) (hx : x ∈ ext L) :
    deg (Anc F L) x + (emptyA F L).card ≤ 5 := by
  let A := L \ emptyA F L
  have le : deg (Anc F L) x ≤ A.card := by
    refine countVia (thru (Anc F L) x) A (fun M a => a ∈ M) ?_ ?_
    · intro M hm
      obtain ⟨anc,_⟩ := mem_thru.mp hm
      obtain ⟨a,h⟩ := card_pos.mp (show 0 < (M ∩ L).card by rw [(S.anc anc).2.1];decide)
      obtain ⟨ma,la⟩ := mem_inter.mp h
      refine ⟨a,mem_sdiff.mpr ⟨la,?_⟩,ma⟩
      intro e
      have pos : 0 < r F L a := card_pos.mpr ⟨M,mem_thru.mpr ⟨anc,ma⟩⟩
      exact pos.ne' (mem_filter.mp e).2
    · intro M hm N hn a ha ma na
      obtain ⟨m,xm⟩ := mem_thru.mp hm
      obtain ⟨n,xn⟩ := mem_thru.mp hn
      have ne : a ≠ x := fun h => (mem_sdiff.mp hx).2 (h ▸ (mem_sdiff.mp ha).1)
      exact S.g.eq (mem_filter.mp m).1 (mem_filter.mp n).1 ne ma xm na xn
  have sub : emptyA F L ⊆ L := filter_subset _ _
  have eq : A.card + (emptyA F L).card = 5 :=
    (card_sdiff_add_card_eq_card sub).trans S.five
  omega

theorem Sparse.localBound (S : Sparse F L) (x : Point) (hx : x ∈ ext L) :
    deg (Anc F L) x + 2 * deg (outer F L) x ≤ 7 := by
  have sub : thru (Anc F L) x ∪ thru (outer F L) x ⊆ thru (core F L) x := by
    intro M h
    rcases mem_union.mp h with l|r
    · exact mem_thru.mpr ⟨mem_union_left _ (mem_thru.mp l).1,(mem_thru.mp l).2⟩
    exact mem_thru.mpr ⟨mem_union_right _ (mem_filter.mp (mem_thru.mp r).1).1,(mem_thru.mp r).2⟩
  have dis : Disjoint (thru (Anc F L) x) (thru (outer F L) x) :=
    disjoint_left.mpr fun _ m n => disjoint_left.mp anc_disjoint_out
      (mem_thru.mp m).1 (mem_filter.mp (mem_thru.mp n).1).1
  have le := card_le_card sub
  rw [card_union_of_disjoint dis] at le
  have bound := S.degree x hx
  unfold deg at *
  omega

theorem Sparse.budget (S : Sparse F L) :
    (Anc F L).card + 4*(emptyA F L).card + 3*(singleA F L).card ≤ 20 := by
  have small : (∑ a ∈ L, (r F L a + (if r F L a = 0 then 4 else 0) +
      (if r F L a = 1 then 3 else 0))) ≤ ∑ _a ∈ L, 4 := by
    apply sum_le_sum
    intro a ha
    have le := left_budget S.g ha
    have eight : (univ \ L).card = 8 := S.eight
    split_ifs <;> omega
  rw [sum_add_distrib,sum_add_distrib,S.dsum.2.2,← sum_filter,← sum_filter,
    sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul,S.five] at small
  unfold emptyA singleA
  omega


variable {U : Line} {C : Line → Fin 13} {G : Board}
theorem Seven.availableSparse (P : Seven F L U C) (S : Sparse F L) (x : Point) (hx : x ∈ ext L) :
    deg (outer F L) x + (if x ∈ U then 1 else 0) ≤
      (univ.filter fun b => low b ∉ cols F L C x).card := by
  let T := thru (core F L) x
  let D := (univ : Finset Shade).filter fun b => low b ∈ cols F L C x
  have le : D.card ≤ (T.erase U).card := by
    refine countVia D (T.erase U) (fun b M => C M = low b) ?_ ?_
    · intro b h
      obtain ⟨M,hm,eq⟩ := mem_image.mp (mem_filter.mp h).2
      obtain ⟨hp,xm⟩ := mem_thru.mp hm
      have ne : M ≠ U := by
        intro e
        rw [e,P.reserve] at eq
        exact (by decide +kernel : ∀ b, (7 : Fin 13) ≠ low b) b eq
      have ml : M ≠ L := fun e => (mem_sdiff.mp hx).2 (e ▸ xm)
      exact ⟨M,mem_erase.mpr ⟨ne,mem_thru.mpr
        ⟨mem_union.mpr ((hp_cases hp).resolve_left ml),xm⟩⟩,eq⟩
    · intro a _ b _ M _ h k
      exact Fin.ext (congrArg (fun z : Fin 13 => z.val) (h.symm.trans k))
  have card : D.card + (univ.filter fun b => low b ∉ cols F L C x).card = 7 := by
    unfold D
    rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
  have bound : T.card + deg (outer F L) x ≤ 7 := S.degree x hx
  split
  · next h =>
      have u : U ∈ T := mem_thru.mpr ⟨mem_union_right _ (mem_filter.mp P.triple).1,h⟩
      have := card_erase_add_one u
      omega
  · have := card_erase_le (a := U) (s := T)
    omega

/-- Only the guaranteed number of cells per point is needed. This avoids
an equality proof for the point budget and the occupied colours. -/
theorem Seven.trimSparse (P : Seven F L U C) (S : Sparse F L) : ∃ G, Trim F L U C G := by
  classical
  choose! A sub size using fun x hx => exists_subset_card_eq (P.availableSparse S x hx)
  let G : Board := univ.filter fun z => z.1 ∈ ext L ∧ z.2 ∈ A z.1
  refine ⟨G,?_,?_⟩
  · intro z hz
    obtain ⟨hx,ha⟩ := (mem_filter.mp hz).2
    exact ⟨(mem_sdiff.mp hx).2,(mem_filter.mp (sub z.1 hx ha)).2⟩
  · intro x hx
    have eq : fibre G x = A x := by ext b; simp [fibre,G,(mem_sdiff.mp hx).2]
    rw [eq,size x hx]

theorem Trim.totalSparse (D : Trim F L U C G) (P : Seven F L U C) (S : Sparse F L) :
    G.card = 3*(outer F L).card+3 := by
  have eq := D.sum univ
  simpa [inter_eq_right.mpr P.out,S.dsum.2.1,(mem_filter.mp P.triple).2] using eq

theorem Sparse.ancOut (S : Sparse F L) (m : M ∈ Anc F L) {N : Line}
    (n : N ∈ outer F L) : (N ∩ M).card ≤ 1 :=
  S.g.linear N (mem_filter.mp (mem_filter.mp n).1).1 M (mem_filter.mp m).1
    (fun h => disjoint_left.mp anc_disjoint_out m (h ▸ (mem_filter.mp n).1))

theorem Trim.endsSparse (D : Trim F L U C G) (P : Seven F L U C) (S : Sparse F L)
    (m : M ∈ Anc F L) :
    (G.filter fun z => z.1 ∈ M).card ≤ (outer F L).card+(U ∩ M).card := by
  rw [D.sum,inter_eq_right.mpr P.out,inter_comm M U]
  apply Nat.add_le_add_right
  calc
    _ = ∑ x ∈ M ∩ ext L, ∑ N ∈ outer F L, if x ∈ N then 1 else 0 := by simp [deg,thru]
    _ ≤ ∑ _N ∈ outer F L, 1 := by
      rw [sum_comm]
      apply sum_le_sum
      intro N n
      rw [← sum_filter]
      have sub : (M ∩ ext L).filter (· ∈ N) ⊆ N ∩ M :=
        fun _ h => mem_inter.mpr ⟨(mem_filter.mp h).2,(mem_inter.mp (mem_filter.mp h).1).1⟩
      rw [sum_const,smul_eq_mul,mul_one]
      exact (card_le_card sub).trans (S.ancOut m n)
    _ = _ := by simp

theorem Trim.shadeBudgetSparse (D : Trim F L U C G) (P : Seven F L U C) (S : Sparse F L)
    (Z : Finset Line) (sub : Z ⊆ Anc F L) (b : Shade)
    (mono : ∀ M ∈ Z, C M = low b) :
    (missed G b).card + Z.card * 2 ≤ 8 := by
  let V := (missed G b).image Prod.fst
  let W := Z.biUnion (· \ L)
  have size : V.card = (missed G b).card := by
    apply card_image_of_injOn
    intro x h y k eq
    exact Prod.ext eq ((mem_filter.mp h).2.trans (mem_filter.mp k).2.symm)
  have dis : (↑Z : Set Line).PairwiseDisjoint (· \ L) := by
    intro M h N k ne
    apply disjoint_left.mpr
    intro x m n
    exact P.paint.proper M (anc_subset_hp (sub h)) N (anc_subset_hp (sub k)) ne
      (not_disjoint_iff.mpr ⟨x,(mem_sdiff.mp m).1,(mem_sdiff.mp n).1⟩)
      ((mono M h).trans (mono N k).symm)
  have count : W.card = Z.card*2 := by
    unfold W
    rw [card_biUnion dis,sum_congr rfl (fun M m => (S.anc (sub m)).2.2),sum_const,smul_eq_mul]
  have sep : Disjoint V W := by
    apply disjoint_left.mpr
    intro x h k
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨M,m,a⟩ := mem_biUnion.mp k
    obtain ⟨good,eq⟩ := mem_filter.mp hz
    apply (D.safe z good).2
    exact mem_image.mpr ⟨M,mem_thru.mpr ⟨anc_subset_hp (sub m),(mem_sdiff.mp a).1⟩,
      (mono M m).trans (congrArg low eq.symm)⟩
  have inside : V ∪ W ⊆ ext L := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hx with l|r
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp l
      exact (D.safe z (mem_filter.mp hz).1).1
    obtain ⟨_,_,a⟩ := mem_biUnion.mp r
    exact (mem_sdiff.mp a).2
  have le := card_le_card inside
  rwa [card_union_of_disjoint sep,size,count,S.eight] at le

variable {N : Single F L → Line} {c : Single F L → Shade}

theorem Singles.poolSparse (A : Singles F L C N c) (D : Trim F L U C G)
    (P : Seven F L U C) (S : Sparse F L) :
    Pool G U (outer F L).card N c := by
  refine ⟨(mem_filter.mp P.triple).2,D.totalSparse P S,?_,?_,
    fun j => S.ancOut (A.mem j).1 P.triple,fun j => D.endsSparse P S (A.mem j).1,?_,?_⟩
  · intro x hx
    rw [D.size x (P.out hx)]
    simp only [hx,ite_true]
    have pos : 0 < deg (outer F L) x := card_pos.mpr ⟨U,mem_thru.mpr ⟨P.triple,hx⟩⟩
    omega
  · intro b
    obtain ⟨x,hx,col⟩ := P.hit b
    exact ⟨x,hx,fun h => (D.safe (x,b) h).2 col⟩
  · intro j
    have le := D.shadeBudgetSparse P S {N j} (singleton_subset_iff.mpr (A.mem j).1) (c j)
      (by simpa using A.colour j)
    rw [card_singleton] at le
    omega
  · intro j k six eq
    have sub : ({N j,N k} : Finset Line) ⊆ Anc F L :=
      insert_subset_iff.mpr ⟨(A.mem j).1,singleton_subset_iff.mpr (A.mem k).1⟩
    have le := D.shadeBudgetSparse P S _ sub (c j) (by
      intro M m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl
      · exact A.colour j
      · rw [A.colour,eq])
    have same : N j = N k := by
      by_contra ne
      rw [card_pair ne] at le
      omega
    apply Subtype.ext
    have size := (S.anc (A.mem j).1).2.1
    apply card_le_one.mp size.le
    · exact mem_inter.mpr ⟨(A.mem j).2,(mem_filter.mp j.property).1⟩
    · rw [same]
      exact mem_inter.mpr ⟨(A.mem k).2,(mem_filter.mp k.property).1⟩

theorem Trim.canSparse (D : Trim F L U C G) (P : Seven F L U C) (S : Sparse F L)
    (a) (ha : a ∈ L) (z) (hz : z ∈ G)
    (off : ∀ M ∈ thru (Anc F L) a, z.1 ∉ M ∧ C M ≠ low z.2) :
    usable F L C a z := by
  obtain ⟨outside,free⟩ := D.safe z hz
  have ne : a ≠ z.1 := fun e => outside (e ▸ ha)
  have miss (M) (hp : M ∈ Hp F L) (ma : a ∈ M) (ml : M ≠ L) :
      z.1 ∉ M ∧ C M ≠ low z.2 := by
    rcases (hp_cases hp).resolve_left ml with anc|out
    · exact off M (mem_thru.mpr ⟨anc,ma⟩)
    exact (disjoint_left.mp (mem_filter.mp out).2 ma ha).elim
  constructor
  · obtain ⟨M,hm,ma,mx⟩ := S.g.complete a z.1 ne
    have nl : M ≠ L := fun e => outside (e ▸ mx)
    have small : (M \ L).card < 2 := by
      by_contra! h
      exact (miss M (mem_filter.mpr ⟨hm,.inr h⟩) ma nl).1 mx
    have one := meet_le S.g S.hl hm nl
    have two := card_sdiff_add_card_inter M L
    have eq : ({a,z.1} : Line) = M := eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨ma,singleton_subset_iff.mpr mx⟩) (by rw [card_pair ne];omega)
    exact mem_E.mpr ⟨ha,outside,eq.symm ▸ hm⟩
  · intro h
    rcases mem_union.mp h with l|r
    · obtain ⟨M,hm,e⟩ := mem_image.mp l
      obtain ⟨hp,ma⟩ := mem_thru.mp hm
      by_cases eq : M = L
      · rw [eq,P.base] at e
        exact (by decide +kernel : ∀ t, (7 : Fin 13) ≠ low t) _ e
      exact (miss M hp ma eq).2 e
    exact free r


end EFL13M33Three.Vacancy

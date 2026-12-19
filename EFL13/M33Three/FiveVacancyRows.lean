module
public import EFL13.M33Three.FiveVacancyBoard

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset LL
variable {F : Finset Line} {L U M : Line} {C : Line → Fin 13} {G : Board}

theorem Scene.ancOut (S : Scene F L) (m : M ∈ Anc F L) {N : Line}
    (n : N ∈ outer F L) : (N ∩ M).card ≤ 1 :=
  S.g.linear N (mem_filter.mp (mem_filter.mp n).1).1 M (mem_filter.mp m).1
    (fun h => disjoint_left.mp anc_disjoint_out m (h ▸ (mem_filter.mp n).1))

theorem Trim.ends (D : Trim F L U C G) (P : Seven F L U C) (S : Scene F L)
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

theorem Trim.shadeBudget (D : Trim F L U C G) (P : Seven F L U C) (S : Scene F L)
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

abbrev Single (F : Finset Line) (L : Line) := ↥(singleA F L)
structure Singles (F : Finset Line) (L : Line) (C : Line → Fin 13)
    (N : Single F L → Line) (c : Single F L → Shade) : Prop where
  row : ∀ j, thru (Anc F L) j.val = {N j}
  colour : ∀ j, C (N j) = low (c j)

theorem Seven.singles (P : Seven F L U C) :
    ∃ N c, Singles F L C N c := by
  classical
  have one (j : Single F L) : (thru (Anc F L) j.val).card = 1 := (mem_filter.mp j.property).2
  choose N row using fun j => card_eq_one.mp (one j)
  have anc (j) : N j ∈ Anc F L := (mem_thru.mp
    (show N j ∈ thru (Anc F L) j.val by rw [row];simp)).1
  choose c colour using fun j => P.middle _ (anc j)
  exact ⟨N,c,row,colour⟩

variable {N : Single F L → Line} {c : Single F L → Shade}
theorem Singles.mem (A : Singles F L C N c) (j) :
    N j ∈ Anc F L ∧ j.val ∈ N j :=
  mem_thru.mp (show N j ∈ thru (Anc F L) j.val by rw [A.row];simp)

theorem Singles.pool (A : Singles F L C N c) (D : Trim F L U C G)
    (P : Seven F L U C) (S : Scene F L) :
    Pool G U (outer F L).card N c := by
  refine ⟨(mem_filter.mp P.triple).2,D.total P S,?_,?_,
    fun j => S.ancOut (A.mem j).1 P.triple,fun j => D.ends P S (A.mem j).1,?_,?_⟩
  · intro x hx
    rw [D.size x (P.out hx)]
    simp only [hx,ite_true]
    have pos : 0 < deg (outer F L) x := card_pos.mpr ⟨U,mem_thru.mpr ⟨P.triple,hx⟩⟩
    omega
  · intro b
    obtain ⟨x,hx,col⟩ := P.hit b
    exact ⟨x,hx,fun h => (D.safe (x,b) h).2 col⟩
  · intro j
    have le := D.shadeBudget P S {N j} (singleton_subset_iff.mpr (A.mem j).1) (c j)
      (by simpa using A.colour j)
    rw [card_singleton] at le
    omega
  · intro j k six eq
    have sub : ({N j,N k} : Finset Line) ⊆ Anc F L :=
      insert_subset_iff.mpr ⟨(A.mem j).1,singleton_subset_iff.mpr (A.mem k).1⟩
    have le := D.shadeBudget P S _ sub (c j) (by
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

end EFL13M33Three.Vacancy

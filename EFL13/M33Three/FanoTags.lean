module
public import EFL13.M33Three.FanoLabel
public import EFL13.M33Three.FanoRoom
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q : Family} {F L M : Line}

theorem four_cap (lin : Linear Q) (t : count Q 3 = 13) (hi : energy Q ≤ 122) (p : Fin 13) :
    degree Q p ≤ 4 := by
  let f (p) := degree Q p * degree Q p + 6 - 5 * degree Q p
  have total : ∑ p : Fin 13, degree Q p = 39 := by
    rw [incidence]
    simp only [univ_inter]
    have three (T : Line) (ht : T ∈ tri Q) : T.card = 3 := (mem_filter.mp ht).2
    change (tri Q).card = 13 at t
    rw [sum_congr rfl three,sum_const,smul_eq_mul,t]
  have calc1 : ∀ i : Fin 7, (i.val*i.val+6-5*i.val) + 5*i.val = i.val*i.val+6 ∧
      (i.val*i.val+6-5*i.val ≤ 5 → i.val ≤ 4) := by decide +kernel
  have eq (r : Fin 13) := calc1 ⟨degree Q r,Nat.lt_succ_of_le (degree_le_six lin r)⟩
  have ef : ∑ r, (f r + 5 * degree Q r) = ∑ r, (degree Q r * degree Q r + 6) :=
    sum_congr rfl (fun r _ => (eq r).1)
  simp only [sum_add_distrib,← mul_sum,total,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at ef
  unfold energy at hi
  have := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ p)
  apply (eq p).2
  change f p ≤ 5
  omega

theorem crossing {T : Line} (ht : T ∈ crosses Q F) :
    T ∈ tri Q ∧ T ∉ withinSet Q F ∧ T ∉ withinSet Q Fᶜ := by
  obtain ⟨a,b⟩ := mem_sdiff.mp ht
  exact ⟨(mem_sdiff.mp a).1,(mem_sdiff.mp a).2,b⟩

theorem co_count (F L : Line) : (F ∩ L).card + (Fᶜ ∩ L).card = L.card := by
  have eq : Fᶜ ∩ L = L \ F := by ext; simp [and_comm]
  rw [eq,inter_comm,card_inter_add_card_sdiff]

theorem tags (lin : Linear Q) (t : count Q 3 = 13) (hi : energy Q ≤ 122)
    (seven : F.card = 7) (plane : (withinSet Q F).card = 7)
    (lc : L ∈ crosses Q F) (mc : M ∈ crosses Q F) (ne : L ≠ M) : TagSizes F L M := by
  obtain ⟨_,_,one,outer,inner⟩ := fano_split lin t hi seven plane
  have other (T) (ht : T ∈ crosses Q F) : (Fᶜ ∩ T).card = 2 := by
    have := co_count F T
    rw [one T ht,(mem_filter.mp (crossing ht).1).2] at this
    omega
  obtain ⟨lq,la,lb⟩ := crossing lc
  obtain ⟨mq,ma,mb⟩ := crossing mc
  refine ⟨seven,one _ lc,one _ mc,other _ lc,other _ mc,disjoint_left.mpr ?_⟩
  intro p pl pm
  by_cases pf : p ∈ F
  · let D := (withinSet Q F).filter (p ∈ ·)
    have size : D.card = 3 := by
      have := inner p pf
      rwa [degree,tri_within] at this
    have ld : L ∉ D := fun h => la (mem_filter.mp h).1
    have md : M ∉ D := fun h => ma (mem_filter.mp h).1
    have sub : insert L (insert M D) ⊆ (tri Q).filter (p ∈ ·) :=
      insert_subset (mem_filter.mpr ⟨lq,pl⟩) (insert_subset (mem_filter.mpr ⟨mq,pm⟩)
        (filter_subset_filter _ (filter_subset _ _)))
    have le := (card_le_card sub).trans (four_cap lin t hi p)
    rw [card_insert_of_notMem (by simp [ne,ld]),card_insert_of_notMem md,size] at le
    omega
  have co : Fᶜ.card = 6 := by rw [card_compl,Fintype.card_fin,seven]
  exact ne (at_most_one lin co (outer p (mem_compl.mpr pf))
    (mem_filter.mp lq).1 lb pl (other _ lc).ge (mem_filter.mp mq).1 mb pm (other _ mc).ge)
end EFL13M33Three.Outside.Regular

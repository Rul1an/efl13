module
public import EFL13.M33Three.TwoTripleCentres
public import EFL13.M33Three.SixStarClosed

@[expose] public section
namespace EFL13M33Three.Outside
set_option maxHeartbeats 1500000
open EFL13Geometry EFL13Completion Finset

/-- After the already coloured six-star, absence of a linked pair forces two or three hubs. -/
theorem ten_hub_count {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (apart : ¬ Linked Q 2) (cap : ∀ p, degree Q p ≤ 5) :
    (highPoints Q 2).card = 2 ∨ (highPoints Q 2).card = 3 := by
  let H := highPoints Q 2
  obtain ⟨low,_,_,_,total⟩ := high_point_bounds lin 2 apart
  change 2*count Q 3 ≤ 2*(13-H.card) at low
  have sm (p) (hp : p ∈ Hᶜ) : degree Q p ≤ 2 := by
    by_contra! h
    exact mem_compl.mp hp (mem_filter.mpr ⟨mem_univ _,h⟩)
  have a := sum_le_sum (s := H) (fun p _ => cap p)
  have b := sum_le_sum sm
  have c := sum_add_sum_compl H (degree Q)
  rw [total,t] at c
  simp only [sum_const,smul_eq_mul,card_compl,Fintype.card_fin] at a b
  change H.card=2 ∨ H.card=3
  omega

/-- With three hubs, each triple hits exactly one hub, the hub degrees are
3,3,4 and every remaining point is on two triples. -/
theorem ten_three_hubs {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (apart : ¬ Linked Q 2) (three : (highPoints Q 2).card=3) :
    let H := highPoints Q 2
    (∀ p ∈ Hᶜ, degree Q p=2) ∧ (∀ T ∈ tri Q, (H ∩ T).card=1) ∧
    ∃ a b c : Fin 13, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ H={a,b,c} ∧
      degree Q a=3 ∧ degree Q b=3 ∧ degree Q c=4 := by
  let H := highPoints Q 2
  obtain ⟨_,_,_,each,total⟩ := high_point_bounds lin 2 apart
  have sm (p) (hp : p ∈ Hᶜ) : degree Q p ≤ 2 := by
    by_contra! h
    exact mem_compl.mp hp (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hcnt : (∑ _p ∈ Hᶜ, 2 : ℕ)=20 := by
    simp [card_compl,H,three]
  have tcnt : (∑ _T ∈ tri Q, 1 : ℕ)=10 := by
    simpa [tri,count] using t
  have ub := sum_le_sum sm
  have hb := sum_le_sum each
  rw [hcnt] at ub
  rw [tcnt,← incidence] at hb
  have split := sum_add_sum_compl H (degree Q)
  rw [total,t] at split
  change (∑ p ∈ H, degree Q p) ≤ 10 at hb
  have eqh : (∑ p ∈ H, degree Q p) = 10 := by omega
  have eql : (∑ p ∈ Hᶜ, degree Q p) = 20 := by omega
  refine ⟨(sum_eq_sum_iff_of_le sm).mp (eql.trans hcnt.symm),
    (sum_eq_sum_iff_of_le each).mp ?_,?_⟩
  · rw [← incidence,tcnt]
    exact eqh
  · obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp three
    change H = {a,b,c} at e
    have low (p) (h : p ∈ H) : 2 < degree Q p := (mem_filter.mp h).2
    have da := low a (e ▸ (by simp))
    have db := low b (e ▸ (by simp))
    have dc := low c (e ▸ (by simp))
    rw [e] at eqh
    simp [ab,ac,bc] at eqh
    by_cases four : degree Q c=4
    · exact ⟨a,b,c,ab,ac,bc,e,by omega,by omega,four⟩
    by_cases fb : degree Q b=4
    · exact ⟨a,c,b,ac,ab,bc.symm,by change H = _; rw [e]; ext x; simp [or_comm],by omega,by omega,fb⟩
    · refine ⟨c,b,a,bc.symm,ac.symm,ab.symm,?_,by omega,by omega,by omega⟩
      change H = _
      rw [e]
      ext x
      simp only [mem_insert,mem_singleton]
      constructor <;> rintro (v|v|v)
      · exact Or.inr (Or.inr v)
      · exact Or.inr (Or.inl v)
      · exact Or.inl v
      · exact Or.inr (Or.inr v)
      · exact Or.inr (Or.inl v)
      · exact Or.inl v

/-- For two hubs, their degrees add to eight, nine, or ten. At most two triples avoid them. -/
theorem ten_two_hubs {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (apart : ¬ Linked Q 2) {a b : Fin 13} (ne : a ≠ b) (H : highPoints Q 2 = {a,b}) :
    8 ≤ degree Q a + degree Q b ∧ degree Q a + degree Q b ≤ 10 ∧
    ((tri Q).filter (fun T => a ∉ T ∧ b ∉ T)).card + degree Q a + degree Q b = 10 := by
  obtain ⟨_,_,_,each,total⟩ := high_point_bounds lin 2 apart
  have sm (p) (hp : p ∈ (highPoints Q 2)ᶜ) : degree Q p ≤ 2 := by
    by_contra! h
    exact mem_compl.mp hp (mem_filter.mpr ⟨mem_univ _,h⟩)
  have ub := sum_le_sum sm
  have split := sum_add_sum_compl (highPoints Q 2) (degree Q)
  rw [total,t,H] at split
  simp [ne] at split
  rw [H] at ub
  simp [ne,card_compl] at ub
  have bound : 8 ≤ degree Q a + degree Q b := by omega
  have dh (x : Fin 13) (hx : x ∈ highPoints Q 2) : 2 < degree Q x := (mem_filter.mp hx).2
  have avoid : ∀ T ∈ tri Q, a ∈ T → b ∉ T := fun T ht ha hb =>
    apart ⟨T,ht,a,ha,b,hb,ne,dh a (H ▸ mem_insert_self _ _),
      dh b (H ▸ mem_insert_of_mem (mem_singleton_self _))⟩
  let A := (tri Q).filter (a ∈ ·)
  let B := (tri Q).filter (b ∈ ·)
  have d : Disjoint A B := disjoint_left.mpr (fun L la lb =>
    avoid L (mem_filter.mp la).1 (mem_filter.mp la).2 (mem_filter.mp lb).2)
  have rest : (tri Q).filter (fun T => a ∉ T ∧ b ∉ T) = tri Q \ (A ∪ B) := by
    ext L
    simp only [A,B,mem_filter,mem_sdiff,mem_union]
    tauto
  have inside : A ∪ B ⊆ tri Q := union_subset (filter_subset _ _) (filter_subset _ _)
  have card := card_sdiff_add_card_eq_card inside
  rw [← rest,card_union_of_disjoint d] at card
  change _ + (degree Q a + degree Q b) = count Q 3 at card
  omega

end EFL13M33Three.Outside

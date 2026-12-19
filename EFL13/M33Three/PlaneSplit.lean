module
public import EFL13.M33Three.WideFull
public import EFL13.M33Three.TriangleCritical
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Plane
open EFL13Geometry EFL13Completion Finset
variable {Q : Family} {F A B C : Line} {x y z : ℕ}
open Single

theorem limit (b : Balanced Q) (S : Line) :
    ∑ p ∈ S, degree Q p ≤ 3 * S.card + 3 := by
  have step (p) (_ : p ∈ S) : degree Q p ≤ 3 + (if 4 ≤ degree Q p then 1 else 0) := by
    have := b.upper p
    split <;> omega
  have h := sum_le_sum step
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul,mul_one] at h
  have le : (S.filter fun p => 4 ≤ degree Q p).card ≤ (high Q).card :=
    card_le_card (filter_subset_filter _ (subset_univ S))
  rw [b.fours] at le
  rw [Nat.mul_comm]
  omega

theorem short (lin : Linear Q) (seven : F.card = 7)
    (inner : ∀ p ∈ F, degree (withinSet Q F) p = 3)
    {T : Line} (tq : T ∈ Q) (outside : T ∉ withinSet Q F) : (F ∩ T).card ≤ 1 := by
  by_contra! big
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (F ∩ T).card by omega)
  obtain ⟨pf,pt⟩ := mem_inter.mp hp
  obtain ⟨sub,sz,_⟩ := reach lin F p (by rw [inner p pf]; decide)
  have eq := eq_of_subset_of_card_le sub (by rw [sz,inner p pf,seven])
  obtain ⟨z,hz,_⟩ := extra lin tq outside pt big
  rw [eq,sdiff_self] at hz
  exact notMem_empty _ hz

theorem split_plane (lin : Linear Q) (t : count Q 3 = 13) (b : Balanced Q)
    (seven : F.card = 7) (plane : (withinSet Q F).card = 7) :
    (∀ p ∈ F, degree (withinSet Q F) p = 3) ∧
    (∀ T ∈ crosses Q F, (F ∩ T).card = 1) ∧
    (((withinSet Q Fᶜ).card = 4 ∧ (crosses Q F).card = 2 ∧
        ∀ p ∈ Fᶜ, degree (withinSet Q Fᶜ) p = 2) ∨
     ((withinSet Q Fᶜ).card = 3 ∧ (crosses Q F).card = 3 ∧
        ∀ p ∈ Fᶜ, degree Q p ≤ 3)) := by
  have co : Fᶜ.card = 6 := by rw [card_compl,Fintype.card_fin,seven]
  have bound (p) (hp : p ∈ Fᶜ) : degree (withinSet Q Fᶜ) p ≤ 2 := by
    have := point_room lin Fᶜ p hp
    omega
  have out := sum_le_sum bound
  rw [inside_sum,sum_const,smul_eq_mul,co] at out
  have le := limit b F
  rw [seven] at le
  have sub : withinSet Q F ⊆ tri Q := filter_subset _ _
  have sub' : withinSet Q Fᶜ ⊆ tri Q \ withinSet Q F := by
    intro T ht
    obtain ⟨tq,tf⟩ := mem_filter.mp ht
    refine mem_sdiff.mpr ⟨tq,fun hf => ?_⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by rw [(mem_filter.mp tq).2]; decide)
    exact mem_compl.mp (tf hx) ((mem_filter.mp hf).2 hx)
  have size : (crosses Q F).card = 13 - 7 - (withinSet Q Fᶜ).card := by
    change (tri Q).card = 13 at t
    rw [crosses,card_sdiff_of_subset sub',card_sdiff_of_subset sub,t,plane]
  have each (T) (ht : T ∈ crosses Q F) : 1 ≤ (F ∩ T).card := by
    by_contra! no
    apply (mem_sdiff.mp ht).2
    refine mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp ht).1).1,fun p pt => mem_compl.mpr (fun pf => ?_)⟩
    have := card_pos.mpr (show (F ∩ T).Nonempty from ⟨p,mem_inter.mpr ⟨pf,pt⟩⟩)
    omega
  have ins (T) (ht : T ∈ withinSet Q F) : (F ∩ T).card = 3 := by
    obtain ⟨tq,tf⟩ := mem_filter.mp ht
    rw [inter_eq_right.mpr tf,(mem_filter.mp tq).2]
  have inner : ∀ p ∈ F, degree (withinSet Q F) p = 3 := by
    intro p hp
    have cap (y) (hy : y ∈ F) : degree (withinSet Q F) y ≤ 3 := by
      have := point_room lin F y hy
      omega
    by_contra ne
    have strict := sum_lt_sum cap ⟨p,hp,lt_of_le_of_ne (cap p hp) ne⟩
    rw [inside_sum,sum_const,smul_eq_mul,seven,plane] at strict
    omega
  refine ⟨inner,fun T ht => le_antisymm
    (short lin seven inner (mem_filter.mp (crossing ht).1).1 (crossing ht).2.1) (each T ht),?_⟩
  have rise := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_one] at rise
  have idn := incidence Q F
  rw [← sum_sdiff sub,← sum_sdiff sub',sum_congr rfl ins,sum_const,smul_eq_mul,plane] at idn
  change _ = (∑ T ∈ crosses Q F, (F ∩ T).card) + _ + _ at idn
  by_cases four : (withinSet Q Fᶜ).card = 4
  · left
    refine ⟨four,by omega,?_⟩
    intro p hp
    by_contra ne
    have strict := sum_lt_sum bound ⟨p,hp,lt_of_le_of_ne (bound p hp) ne⟩
    rw [inside_sum,sum_const,smul_eq_mul,co,four] at strict
    omega
  right
  refine ⟨by omega,by omega,?_⟩
  intro p hp
  have u := limit b (insert p F)
  rw [sum_insert (mem_compl.mp hp),card_insert_of_notMem (mem_compl.mp hp),seven] at u
  omega

open Wide in
theorem two (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (seven : F.card = 7)
    (inner : ∀ p ∈ F, degree (withinSet Q F) p = 3)
    (one : ∀ T ∈ crosses Q F, (F ∩ T).card = 1)
    (four : (withinSet Q Fᶜ).card = 4) (two : (crosses Q F).card = 2)
    (outer : ∀ p ∈ Fᶜ, degree (withinSet Q Fᶜ) p = 2) : Colorable Q := by
  obtain ⟨L,M,ne,eq⟩ := card_eq_two.mp two
  have lc : L ∈ crosses Q F := by rw [eq]; simp
  have mc : M ∈ crosses Q F := by rw [eq]; simp
  have stat := marks lin seven lc mc ne one outer
  have oneM := right_size mc (one M mc)
  have sizes (T) (ht : T ∈ Q) : T.card = 2 ∨ T.card = 3 := by
    have := sz T ht
    have := cap T ht
    omega
  apply Wide.shape_ok lin stat sizes
  intro T ht
  rcases sizes T ht with d|d
  · exact Wide.pair_shape lin seven inner outer lc mc oneM stat ht d
  by_cases inside : T ⊆ F
  · simp [Wide.shape,d,inter_eq_right.mpr inside]
  by_cases out : T ⊆ Fᶜ
  · have tt : T ∈ withinSet Q Fᶜ := mem_filter.mpr ⟨mem_filter.mpr ⟨ht,d⟩,out⟩
    have a := outside_meets lin outer four (mem_filter.mp (crossing lc).1).1
      (crossing lc).2.2 stat.lo T tt
    have b := outside_meets lin outer four (mem_filter.mp (crossing mc).1).1
      (crossing mc).2.2 oneM T tt
    have z := co_count F T
    rw [inter_eq_right.mpr out,d] at z
    rw [lift_out out]
    simp [Wide.shape,d,a,b,show (F ∩ T).card = 0 by omega]
  have cr : T ∈ crosses Q F := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,d⟩,
    fun h => inside (mem_filter.mp h).2⟩,fun h => out (mem_filter.mp h).2⟩
  rw [eq,mem_insert,mem_singleton] at cr
  rcases cr with rfl|rfl
  · simp [Wide.shape,d]
  · rw [inter_assoc,inter_self]
    simp [Wide.shape,d,oneM,one _ mc]

end EFL13M33Three.Outside.Regular.Plane

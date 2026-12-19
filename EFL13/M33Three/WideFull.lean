module
public import EFL13.M33Three.WideShape
public import EFL13.M33Three.WideSplit
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Wide
open EFL13Geometry EFL13Completion Finset
variable {Q : Family} {F L M : Line}

theorem right_size (mc : M ∈ crosses Q F) (one : (F ∩ M).card = 1) : (Fᶜ ∩ M).card = 2 := by
  have := co_count F M
  rw [one,(mem_filter.mp (crossing mc).1).2] at this
  omega

theorem marks (lin : Linear Q) (seven : F.card = 7) (lc : L ∈ crosses Q F)
    (mc : M ∈ crosses Q F) (ne : L ≠ M)
    (one : ∀ T ∈ crosses Q F, (F ∩ T).card = 1)
    (outer : ∀ p ∈ Fᶜ, degree (withinSet Q Fᶜ) p = 2) :
    TagSizes F L (Fᶜ ∩ M) := by
  have a := right_size lc (one _ lc)
  have b := right_size mc (one _ mc)
  refine ⟨seven,one _ lc,?_,a,?_,disjoint_left.mpr ?_⟩
  · rw [← inter_assoc,inter_compl,empty_inter,card_empty]
  · rwa [← inter_assoc,inter_self]
  intro p pl pm
  obtain ⟨pf,pm⟩ := mem_inter.mp pm
  have co : Fᶜ.card = 6 := by rw [card_compl,Fintype.card_fin,seven]
  exact ne (at_most_one lin co (outer p pf) (mem_filter.mp (crossing lc).1).1
    (crossing lc).2.2 pl a.ge (mem_filter.mp (crossing mc).1).1 (crossing mc).2.2 pm b.ge)

theorem lift_out {T : Line} (out : T ⊆ Fᶜ) : (Fᶜ ∩ M) ∩ T = M ∩ T := by
  ext p
  simp only [mem_inter]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨out h.2,h.1⟩,h.2⟩⟩

theorem pair_shape (lin : Linear Q) (seven : F.card = 7)
    (inner : ∀ p ∈ F, degree (withinSet Q F) p = 3)
    (outer : ∀ p ∈ Fᶜ, degree (withinSet Q Fᶜ) p = 2)
    (lc : L ∈ crosses Q F) (mc : M ∈ crosses Q F) (oneM : (Fᶜ ∩ M).card = 2) (stat : TagSizes F L (Fᶜ ∩ M))
    {T : Line} (tq : T ∈ Q) (ct : T.card = 2) :
    shape T.card (F ∩ T).card (L ∩ T).card ((Fᶜ ∩ M) ∩ T).card = true := by
  have pair (B : Line) : T ∉ withinSet Q B := by
    intro ht
    have := (mem_filter.mp (mem_filter.mp ht).1).2
    omega
  have diff (U) (uc : U ∈ crosses Q F) : T ≠ U := by
    have := (mem_filter.mp (crossing uc).1).2
    intro e
    rw [e] at ct
    omega
  have one (U) (uc : U ∈ crosses Q F) : (U ∩ T).card ≤ 1 :=
    lin U (mem_filter.mp (crossing uc).1).1 T tq (diff U uc).symm
  have co : Fᶜ.card = 6 := by rw [card_compl,Fintype.card_fin,seven]
  by_cases zero : (F ∩ T).card = 0
  · have no (U) (uc : U ∈ crosses Q F) (du : (Fᶜ ∩ U).card = 2) : (U ∩ T).card = 0 := by
      by_contra bad
      obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
      obtain ⟨pu,pt⟩ := mem_inter.mp hp
      have pf : p ∈ Fᶜ := mem_compl.mpr (fun f => (Nat.ne_of_gt
        (card_pos.mpr (show (F ∩ T).Nonempty from ⟨p,mem_inter.mpr ⟨f,pt⟩⟩))) zero)
      have wide := co_count F T
      exact diff U uc (at_most_one lin co (outer p pf) tq (pair _) pt (by omega)
        (mem_filter.mp (crossing uc).1).1 (crossing uc).2.2 pu du.ge)
    have out : T ⊆ Fᶜ := fun _ h => mem_compl.mpr (fun f =>
      (Nat.ne_of_gt (card_pos.mpr (show (F ∩ T).Nonempty from ⟨_,mem_inter.mpr ⟨f,h⟩⟩))) zero)
    rw [lift_out out]
    simp [shape,ct,zero,no L lc stat.lo,no M mc oneM]
  have first : (F ∩ T).card = 1 := by
    by_contra ne
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
    obtain ⟨pf,pt⟩ := mem_inter.mp hp
    obtain ⟨sub,sz,_⟩ := reach lin F p (by rw [inner p pf]; decide)
    have eq := eq_of_subset_of_card_le sub (by rw [sz,inner p pf,seven])
    obtain ⟨z,hz,_⟩ := extra lin tq (pair F) pt (by omega)
    rw [eq,sdiff_self] at hz
    exact notMem_empty _ hz
  simp [shape,ct,first,one L lc]

/-- Every space with seven triples supported on seven points, in the range of excess at most two. -/
theorem fano_colour (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13) (hi : ∑ p : Fin 13, (degree Q p - 3) ≤ 2)
    (seven : F.card = 7) (plane : (withinSet Q F).card = 7) : Colorable Q := by
  obtain ⟨four,two,one,outer,inner⟩ := fano_split lin t hi seven plane
  obtain ⟨L,M,ne,eq⟩ := card_eq_two.mp two
  have lc : L ∈ crosses Q F := by rw [eq]; simp
  have mc : M ∈ crosses Q F := by rw [eq]; simp
  have stat := marks lin seven lc mc ne one outer
  have oneM := right_size mc (one M mc)
  have sizes (T) (ht : T ∈ Q) : T.card = 2 ∨ T.card = 3 := by
    have := sz T ht
    have := cap T ht
    omega
  apply shape_ok lin stat sizes
  intro T ht
  rcases sizes T ht with d|d
  · exact pair_shape lin seven inner outer lc mc oneM stat ht d
  by_cases inside : T ⊆ F
  · simp [shape,d,inter_eq_right.mpr inside]
  by_cases out : T ⊆ Fᶜ
  · have tt : T ∈ withinSet Q Fᶜ := mem_filter.mpr ⟨mem_filter.mpr ⟨ht,d⟩,out⟩
    have a := outside_meets lin outer four (mem_filter.mp (crossing lc).1).1
      (crossing lc).2.2 stat.lo T tt
    have b := outside_meets lin outer four (mem_filter.mp (crossing mc).1).1
      (crossing mc).2.2 oneM T tt
    have z := co_count F T
    rw [inter_eq_right.mpr out,d] at z
    rw [lift_out out]
    simp [shape,d,a,b,show (F ∩ T).card = 0 by omega]
  have cr : T ∈ crosses Q F := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,d⟩,
    fun h => inside (mem_filter.mp h).2⟩,fun h => out (mem_filter.mp h).2⟩
  rw [eq,mem_insert,mem_singleton] at cr
  rcases cr with rfl|rfl
  · simp [shape,d]
  · rw [inter_assoc,inter_self]
    simp [shape,d,oneM,one _ mc]

end EFL13M33Three.Outside.Regular.Wide

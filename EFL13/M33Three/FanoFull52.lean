module
public import EFL13.M33Three.FanoTags
public import EFL13.M33Three.FanoShape
public import EFL13.M33Three.TwoLowPin
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q : Family} {F L M : Line}

theorem pair_shape (lin : Linear Q) (seven : F.card = 7)
    (inner : ∀ p ∈ F, degree (withinSet Q F) p = 3)
    (outer : ∀ p ∈ Fᶜ, degree (withinSet Q Fᶜ) p = 2)
    (lc : L ∈ crosses Q F) (mc : M ∈ crosses Q F) (stat : TagSizes F L M)
    {T : Line} (tq : T ∈ Q) (ct : T.card = 2) :
    shape T.card (F ∩ T).card (L ∩ T).card (M ∩ T).card = true := by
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
    simp [shape,ct,zero,no L lc stat.lo,no M mc stat.ro]
  have first : (F ∩ T).card = 1 := by
    by_contra ne
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
    obtain ⟨pf,pt⟩ := mem_inter.mp hp
    obtain ⟨sub,sz,_⟩ := reach lin F p (by rw [inner p pf]; decide)
    have eq := eq_of_subset_of_card_le sub (by rw [sz,inner p pf,seven])
    obtain ⟨z,hz,_⟩ := extra lin tq (pair F) pt (by omega)
    rw [eq,sdiff_self] at hz
    exact notMem_empty _ hz
  simp [shape,ct,first,one L lc,one M mc]

/-- Every space with seven triples supported on seven points, in the low energy range. -/
theorem fano_colour (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13) (hi : energy Q ≤ 122)
    (seven : F.card = 7) (plane : (withinSet Q F).card = 7) : Colorable Q := by
  obtain ⟨four,two,_,outer,inner⟩ := fano_split lin t hi seven plane
  obtain ⟨L,M,ne,eq⟩ := card_eq_two.mp two
  have lc : L ∈ crosses Q F := by rw [eq]; simp
  have mc : M ∈ crosses Q F := by rw [eq]; simp
  have stat := tags lin t hi seven plane lc mc ne
  have sizes (T) (ht : T ∈ Q) : T.card = 2 ∨ T.card = 3 := by
    have := sz T ht
    have := cap T ht
    omega
  apply shape_ok lin stat sizes
  intro T ht
  rcases sizes T ht with d|d
  · exact pair_shape lin seven inner outer lc mc stat ht d
  by_cases inside : T ⊆ F
  · simp [shape,d,inter_eq_right.mpr inside]
  by_cases out : T ⊆ Fᶜ
  · have tt : T ∈ withinSet Q Fᶜ := mem_filter.mpr ⟨mem_filter.mpr ⟨ht,d⟩,out⟩
    have a := outside_meets lin outer four (mem_filter.mp (crossing lc).1).1
      (crossing lc).2.2 stat.lo T tt
    have b := outside_meets lin outer four (mem_filter.mp (crossing mc).1).1
      (crossing mc).2.2 stat.ro T tt
    have z := co_count F T
    rw [inter_eq_right.mpr out,d] at z
    simp [shape,d,a,b,show (F ∩ T).card = 0 by omega]
  have cr : T ∈ crosses Q F := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,d⟩,
    fun h => inside (mem_filter.mp h).2⟩,fun h => out (mem_filter.mp h).2⟩
  rw [eq,mem_insert,mem_singleton] at cr
  rcases cr with rfl|rfl <;> simp [shape,d]

def Needs52 (Q : Family) :=
  Residual Q ∧ (energy Q ≤ 122 → ∀ F : Line, F.card = 7 → (withinSet Q F).card ≠ 7)

theorem reduce_fano (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (solve : Needs52 Q → Colorable Q) : Colorable Q := by
  apply reduce_two lin sz cov cap t
  intro r
  by_cases col : Colorable Q
  · exact col
  exact solve ⟨r,fun hi _ seven plane => col (fano_colour lin sz cap t hi seven plane)⟩
end EFL13M33Three.Outside.Regular

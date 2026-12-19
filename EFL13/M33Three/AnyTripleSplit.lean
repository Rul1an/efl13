module
public import EFL13.M33Three.TenLinkedMaximum
public import EFL13.M33Three.TenMissingPartition
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Finset

/-- Both stars share the chosen triple. Their remaining matchings avoid all three of its points
except their own centres. The number of residual triples is determined by the two degrees. -/
theorem linked_split_any {Q : Family} (lin : Linear Q)
    {a b : Fin 13} (h : OrderedHubs Q a b) :
    ∃ T ∈ tri Q, ∃ c : Fin 13, a ≠ c ∧ b ≠ c ∧ T={a,b,c} ∧
      (∀ L ∈ (fan Q a).erase T, b ∉ L ∧ c ∉ L) ∧
      (∀ L ∈ (fan Q b).erase T, a ∉ L ∧ c ∉ L) ∧
      (fan Q a).erase T ∩ (fan Q b).erase T = ∅ ∧
      ((tri Q) \ (fan Q a ∪ fan Q b)).card + degree Q a + degree Q b = count Q 3 + 1 ∧
      (∀ L ∈ (tri Q) \ (fan Q a ∪ fan Q b), a ∉ L ∧ b ∉ L) := by
  obtain ⟨ab,⟨T,ht,at',bt⟩,_,_⟩ := h
  obtain ⟨qt,size⟩ := mem_filter.mp ht
  have two : (T.erase a).card=2 := by rw [card_erase_of_mem at',size]
  have ba : b ∈ T.erase a := mem_erase.mpr ⟨ab.symm,bt⟩
  have one : ((T.erase a).erase b).card=1 := by rw [card_erase_of_mem ba,two]
  obtain ⟨c,sc⟩ := card_eq_one.mp one
  have cm : c ∈ (T.erase a).erase b := sc ▸ mem_singleton_self _
  have bc := (mem_erase.mp cm).1.symm
  have ac := (mem_erase.mp (mem_erase.mp cm).2).1.symm
  have ct := (mem_erase.mp (mem_erase.mp cm).2).2
  have form : T={a,b,c} := by rw [← sc,insert_erase ba,insert_erase at']
  have solitary {L : Line} (hl : L ∈ tri Q) (diff : L ≠ T) {p q : Fin 13}
      (neq : p ≠ q) (pl : p ∈ L) (pt : p ∈ T) (qq : q ∈ T) : q ∉ L := by
    intro ql
    have sub : ({p,q} : Line) ⊆ L ∩ T := insert_subset (mem_inter.mpr ⟨pl,pt⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨ql,qq⟩))
    have low := card_le_card sub
    rw [card_pair neq] at low
    have := lin _ (mem_filter.mp hl).1 _ qt diff
    omega
  have first : ∀ L ∈ (fan Q a).erase T, b ∉ L ∧ c ∉ L := by
    intro L hl
    obtain ⟨ne,fa⟩ := mem_erase.mp hl
    obtain ⟨tr,al⟩ := mem_filter.mp fa
    exact ⟨solitary tr ne ab al at' bt,solitary tr ne ac al at' ct⟩
  have second : ∀ L ∈ (fan Q b).erase T, a ∉ L ∧ c ∉ L := by
    intro L hl
    obtain ⟨ne,fb⟩ := mem_erase.mp hl
    obtain ⟨tr,bl⟩ := mem_filter.mp fb
    exact ⟨solitary tr ne ab.symm bl bt at',solitary tr ne bc bl bt ct⟩
  have common : fan Q a ∩ fan Q b={T} := by
    ext L
    constructor
    · intro l
      obtain ⟨fa,fb⟩ := mem_inter.mp l
      by_contra v
      exact (first _ (mem_erase.mpr ⟨fun eq => v (mem_singleton.mpr eq),fa⟩)).1 (mem_filter.mp fb).2
    · rintro lx
      rw [mem_singleton.mp lx]
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨ht,at'⟩,mem_filter.mpr ⟨ht,bt⟩⟩
  refine ⟨T,ht,c,ac,bc,form,first,second,?_,?_,?_⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro L l
    obtain ⟨fa,fb⟩ := mem_inter.mp l
    exact (first _ fa).1 (mem_filter.mp (mem_erase.mp fb).2).2
  · have u := card_union_add_card_inter (fan Q a) (fan Q b)
    rw [common,card_singleton] at u
    have rest := card_sdiff_add_card_eq_card (union_subset (filter_subset _ _) (filter_subset _ _) :
         fan Q a ∪ fan Q b ⊆ tri Q)
    have t : (tri Q).card = count Q 3 := rfl
    change (fan Q a ∪ fan Q b).card + 1 = degree Q a + degree Q b at u
    omega
  · intro L hl
    obtain ⟨tr,none⟩ := mem_sdiff.mp hl
    exact ⟨fun al => none (mem_union_left _ (mem_filter.mpr ⟨tr,al⟩)),
      fun bl => none (mem_union_right _ (mem_filter.mpr ⟨tr,bl⟩))⟩
end EFL13M33Three.Outside

module
public import EFL13.M25Two.Exterior25
public import EFL13.AnkerBuren
@[expose] public section

namespace EFLAnchorOneOutside
open Finset EFL13Geometry EFL13M25TwoQuads
variable {Q S C : Family} {F : Line}

private theorem budget (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    (sub : S ⊆ Q.erase F) {x : Fin 13} (hx : x ∈ F) :
    ∑ L ∈ star S x, (L.card-1) ≤ 8 := by
  have fmem : F ∈ star Q x := mem_filter.mpr ⟨hF,hx⟩
  have incl : star S x ⊆ (star Q x).erase F := fun _ h => by
    obtain ⟨mem,hit⟩ := mem_filter.mp h
    obtain ⟨ne,inQ⟩ := mem_erase.mp (sub mem)
    exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨inQ,hit⟩⟩
  have upper := sum_le_sum_of_subset incl (f:=fun L : Line => L.card-1)
  have both := sum_erase_add (star Q x) (fun L => L.card-1) fmem
  have tot := EFLLeeg15.graadL g x
  change (∑ L ∈ star Q x, (L.card-1)) = 12 at tot
  omega

private theorem misses (g : EFLLeeg15.Lineair Q) (sub : S ⊆ Q.erase F)
    (ce : C ⊆ exterior Q F) (sc : (C.biUnion id).card ≤ 3) {x : Fin 13} (hx : x ∈ F)
    (large : 3 < (star S x).card) : ∃ L ∈ star S x, Disjoint L (C.biUnion id) := by
  by_contra! no
  have meet (L : Line) (hl : L ∈ star S x) : ∃ y, y ∈ L ∧ y ∈ C.biUnion id :=
    not_disjoint_iff.mp (no L hl)
  choose! w hw using meet
  have inc : (star S x).card ≤ (C.biUnion id).card := by
    apply card_le_card_of_injOn w
    · exact fun L hl => (hw L hl).2
    · intro L hl M hm eq
      obtain ⟨N,hn,zN⟩ := mem_biUnion.mp (hw L hl).2
      have ne : w L ≠ x := fun e => disjoint_left.mp (mem_filter.mp (ce hn)).2 zN (e.symm ▸ hx)
      exact EFLLeeg15.uniekL g (mem_of_mem_erase (sub (mem_filter.mp hl).1))
        (mem_of_mem_erase (sub (mem_filter.mp hm).1)) ne (hw L hl).1 (mem_filter.mp hl).2
        (eq ▸ (hw M hm).1) (mem_filter.mp hm).2
  omega

/-- All lines anchored on a five may share twelve colours with one exterior line
using at most three points, provided at most eleven anchored lines have size ≥4. -/
theorem color (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    (big : ((anchored Q F).filter (fun L => 4 ≤ L.card)).card ≤ 11)
    (ce : C ⊆ exterior Q F) (small : C.card ≤ 1) (sc : (C.biUnion id).card ≤ 3) :
    EFLCritical.Colorable (anchored Q F ∪ C) 12 := by
  by_contra bad
  obtain ⟨B,hB,badB,_,crit⟩ := EFLCritical.critical_core _ bad
  let S := B ∩ anchored Q F
  have inB : S ⊆ B := inter_subset_left
  have inA : S ⊆ anchored Q F := inter_subset_right
  have sub : S ⊆ Q.erase F := inA.trans (filter_subset _ _)
  have hit (L : Line) (hl : L ∈ S) : ¬ Disjoint L F := (mem_filter.mp (inA hl)).2
  have extra (L : Line) : EFLCritical.neighbors B L \ S ⊆ C := by
    intro M hm
    obtain ⟨hn,nS⟩ := mem_sdiff.mp hm
    have mb := (mem_erase.mp (mem_filter.mp hn).1).2
    exact (mem_union.mp (hB mb)).resolve_left (fun ma => nS (mem_inter.mpr ⟨mb,ma⟩))
  have noShort (k : ℕ) (k12 : k=1 ∨ k=2) (lower : ∀ M ∈ S, k ≤ M.card-1) :
      ∀ L ∈ S, L.card-1 ≠ k := by
    intro L hl eq
    obtain ⟨x,hxL,hxF⟩ := not_disjoint_iff.mp (hit L hl)
    let T := star S x
    have sum := budget g hF f5 sub hxF
    change (∑ M ∈ T, (M.card-1)) ≤ 8 at sum
    have min (M : Line) (hm : M ∈ T) := lower M (mem_filter.mp hm).1
    have cost := sum_le_sum min
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at cost
    have n := EFLReserveRows.anchored_neighbors (H:=B) g hF f5 sub hit hl hxF hxL
    change _ ≤ T.card-1 + 4*(L.card-1) + _ at n
    have := (card_le_card (extra L)).trans small
    have := crit L (inB hl)
    have tight : T.card*k = 8 ∧ 4 ≤ T.card ∧ T.card + 4*k ≤ 12 := by
      rcases k12 with rfl|rfl <;> simp_all <;> omega
    obtain ⟨M,hm,apart⟩ := misses g sub ce sc hxF tight.2.1
    have same : M.card-1 = k := by
      have eql : (∑ _N ∈ T, k) = ∑ N ∈ T, (N.card-1) := by
        rw [sum_const,nsmul_eq_mul,Nat.cast_id,tight.1]
        omega
      exact ((sum_eq_sum_iff_of_le min).mp eql M hm).symm
    obtain ⟨ms,xm⟩ := mem_filter.mp hm
    have v := EFLReserveRows.anchored_neighbors (H:=B) g hF f5 sub hit ms hxF xm
    change _ ≤ T.card-1 + 4*(M.card-1) + _ at v
    have empty : EFLCritical.neighbors B M \ S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro N hn
      obtain ⟨z,hz⟩ := (mem_filter.mp (mem_sdiff.mp hn).1).2
      exact disjoint_left.mp apart (mem_inter.mp hz).1 (mem_biUnion.mpr ⟨N,extra M hn,(mem_inter.mp hz).2⟩)
    rw [empty,card_empty] at v
    have := crit M (inB ms)
    omega
  have one (L : Line) (hl : L ∈ S) : 1 ≤ L.card-1 := by
    have := g.size L (mem_of_mem_erase (sub hl))
    omega
  have two (L : Line) (hl : L ∈ S) : 2 ≤ L.card-1 := by
    have := one L hl
    have := noShort 1 (Or.inl rfl) one L hl
    omega
  have incl : B ⊆ (anchored Q F).filter (fun L => 4 ≤ L.card) ∪ C := by
    intro L hl
    rcases mem_union.mp (hB hl) with ha|hc
    · have hS : L ∈ S := mem_inter.mpr ⟨hl,ha⟩
      have := two L hS
      have := noShort 2 (Or.inr rfl) two L hS
      exact mem_union_left _ (mem_filter.mpr ⟨ha,by omega⟩)
    · exact mem_union_right _ hc
  have bound : B.card ≤ 12 := ((card_le_card incl).trans (card_union_le _ _)).trans (Nat.add_le_add big small)
  exact (Nat.not_lt_of_ge bound) (EFLCritical.lt_card_of_bad B badB)

end EFLAnchorOneOutside

module
public import EFL13.AnchorColour
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

namespace EFL13Geometry
open Finset
variable {Q : Family}

private def star (Q : Family) (x : Fin 13) : Family := Q.filter (fun L => x ∈ L)

private theorem eq_of_shared_pair (lin : Linear Q) {L M : Line} (hL : L ∈ Q) (hM : M ∈ Q)
    {x y : Fin 13} (ne : x ≠ y) (hxL : x ∈ L) (hyL : y ∈ L) (hxM : x ∈ M) (hyM : y ∈ M) :
    L = M := by
  by_contra hn
  have b := lin L hL M hM hn
  have incl : ({x,y} : Line) ⊆ L ∩ M := insert_subset (mem_inter.mpr ⟨hxL,hxM⟩)
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyL,hyM⟩))
  have := card_le_card incl
  rw [card_pair ne] at this
  omega

private theorem point_budget (lin : Linear Q) (x : Fin 13) :
    ∑ L ∈ star Q x, (L.card - 1) ≤ 12 := by
  have apart : (star Q x : Set Line).PairwiseDisjoint (fun L => L.erase x) := by
    intro L hL M hM hne
    refine disjoint_left.mpr ?_
    intro y hyL hyM
    obtain ⟨hL,hxL⟩ := mem_filter.mp (mem_coe.mp hL)
    obtain ⟨hM,hxM⟩ := mem_filter.mp (mem_coe.mp hM)
    obtain ⟨hyx,hyL⟩ := mem_erase.mp hyL
    exact hne (eq_of_shared_pair lin hL hM hyx hyL hxL (mem_erase.mp hyM).2 hxM)
  have incl : (star Q x).biUnion (fun L => L.erase x) ⊆ (univ : Line).erase x := by
    intro y hy
    obtain ⟨L,_,hyL⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp hyL).1,mem_univ _⟩
  have b := card_le_card incl
  rw [card_biUnion apart, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at b
  have e : (∑ L ∈ star Q x, (L.card - 1)) = ∑ L ∈ star Q x, (L.erase x).card :=
    sum_congr rfl (fun L hL => (card_erase_of_mem (mem_filter.mp hL).2).symm)
  exact e.trans_le b

private theorem point_six (lin : Linear Q) (size : ∀ L ∈ Q, 3 ≤ L.card) (x : Fin 13) :
    (star Q x).card ≤ 6 := by
  have lo : ∑ _L ∈ star Q x, 2 ≤ ∑ L ∈ star Q x, (L.card - 1) := by
    apply sum_le_sum
    intro L hL
    have := size L (mem_filter.mp hL).1
    omega
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at lo
  have := point_budget lin x
  omega

private theorem point_five (lin : Linear Q) (size : ∀ L ∈ Q, 3 ≤ L.card)
    {x : Fin 13} {A : Line} (hA : A ∈ Q) (cA : A.card = 5) (hx : x ∈ A) :
    (star Q x).card ≤ 5 := by
  have hAx : A ∈ star Q x := mem_filter.mpr ⟨hA,hx⟩
  have lo : ∑ _L ∈ (star Q x).erase A, 2 ≤ ∑ L ∈ (star Q x).erase A, (L.card - 1) := by
    apply sum_le_sum
    intro L hL
    have := size L (mem_filter.mp (mem_erase.mp hL).2).1
    omega
  rw [sum_const, card_erase_of_mem hAx, nsmul_eq_mul, Nat.cast_id] at lo
  have e := sum_erase_add (star Q x) (fun L : Line => L.card - 1) hAx
  rw [cA] at e
  have := point_budget lin x
  omega

private def fives (Q : Family) : Family := Q.filter (fun L => L.card = 5)

private theorem fives_union_large (lin : Linear Q) (f3 : count Q 5 = 3) :
    12 ≤ ((fives Q).biUnion id).card := by
  obtain ⟨A,hA⟩ := card_pos.mp (show 0 < (fives Q).card from by rw [show (fives Q).card = 3 from f3]; decide)
  have two : ((fives Q).erase A).card = 2 := by rw [card_erase_of_mem hA, show (fives Q).card = 3 from f3]
  obtain ⟨B,C,hBC,hrest⟩ := card_eq_two.mp two
  have hB : B ∈ (fives Q).erase A := hrest ▸ mem_insert_self B {C}
  have hC : C ∈ (fives Q).erase A := hrest ▸ mem_insert_of_mem (mem_singleton_self C)
  have da := mem_filter.mp hA
  have db := mem_filter.mp (mem_erase.mp hB).2
  have dc := mem_filter.mp (mem_erase.mp hC).2
  have ab := lin A da.1 B db.1 (mem_erase.mp hB).1.symm
  have ac := lin A da.1 C dc.1 (mem_erase.mp hC).1.symm
  have bc := lin B db.1 C dc.1 hBC
  have hab := card_union_add_card_inter A B
  have habc := card_union_add_card_inter (A ∪ B) C
  have overlap : ((A ∪ B) ∩ C).card ≤ 2 := by
    rw [union_inter_distrib_right]
    exact (card_union_le _ _).trans (by omega)
  have all : fives Q = {A,B,C} := by
    have e := insert_erase hA
    symm
    rwa [hrest] at e
  simp only [all, biUnion_insert, singleton_biUnion, id_eq, ← union_assoc]
  omega

private theorem neighbor_bound (lin : Linear Q) (size : ∀ L ∈ Q, 3 ≤ L.card)
    {H : Family} (sub : H ⊆ Q) {M : Line} (hm : M ∈ H)
    (cM : M.card = 3) (covered : M ⊆ (fives Q).biUnion id) :
    (EFLCritical.neighbors H M).card ≤ 12 := by
  have incl : EFLCritical.neighbors H M ⊆ M.biUnion (fun x => (star Q x).erase M) := by
    intro L hL
    obtain ⟨hL,x,hx⟩ := mem_filter.mp hL
    obtain ⟨hxM,hxL⟩ := mem_inter.mp hx
    obtain ⟨hne,hH⟩ := mem_erase.mp hL
    exact mem_biUnion.mpr ⟨x,hxM,mem_erase.mpr ⟨hne,mem_filter.mpr ⟨sub hH,hxL⟩⟩⟩
  have b := (card_le_card incl).trans card_biUnion_le
  have each (x : Fin 13) (hx : x ∈ M) : ((star Q x).erase M).card ≤ 4 := by
    obtain ⟨A,hA,ha⟩ := mem_biUnion.mp (covered hx)
    obtain ⟨hQ,cA⟩ := mem_filter.mp hA
    have bd := point_five lin size hQ cA ha
    have hmStar : M ∈ star Q x := mem_filter.mpr ⟨sub hm,hx⟩
    rw [card_erase_of_mem hmStar]
    omega
  have hi := sum_le_sum each
  rw [sum_const, cM] at hi
  exact b.trans hi

/-- Linear families of triples and exactly three five-point lines on 13
points are 13-colourable. Pair coverage and an exact total are unnecessary. -/
theorem three_fives_triples_colorable (lin : Linear Q)
    (rank : ∀ L ∈ Q, L.card = 3 ∨ L.card = 5) (f3 : count Q 5 = 3) :
    EFL13Completion.Colorable Q := by
  suffices color : EFLCritical.Colorable Q 13 by
    obtain ⟨c, bound, proper⟩ := color
    refine ⟨fun L => ⟨c L.val, bound _ L.property⟩, ?_⟩
    intro L M ne meet eq
    obtain ⟨x,hx,hy⟩ := meet
    exact proper _ L.property _ M.property (fun e => ne (Subtype.ext e))
      ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ (congrArg Fin.val eq)
  by_contra bad
  obtain ⟨H, sub, badH, _, critical⟩ := EFLCritical.critical_core Q bad
  let U := (fives Q).biUnion id
  let B : Line := univ \ U
  have outside : B.card ≤ 1 := by
    have large := fives_union_large lin f3
    change 12 ≤ U.card at large
    rw [show B = univ \ U from rfl, card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin]
    omega
  have size (L : Line) (hL : L ∈ Q) : 3 ≤ L.card := by
    rcases rank L hL with h | h <;> omega
  have remain : H ⊆ fives Q ∪ B.biUnion (star Q) := by
    intro M hm
    rcases rank M (sub hm) with c3 | c5
    · have hnot : ¬ M ⊆ U := by
        intro hcov
        have b := neighbor_bound lin size sub hm c3 hcov
        have d := critical M hm
        omega
      obtain ⟨x,hx,hxU⟩ := not_subset.mp hnot
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨x,mem_sdiff.mpr ⟨mem_univ _,hxU⟩,mem_filter.mpr ⟨sub hm,hx⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨sub hm,c5⟩)
  have cardB := card_biUnion_le (s := B) (t := star Q)
  have sumB := sum_le_sum (s := B) (fun x _ => point_six lin size x)
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at sumB
  have b := (card_le_card remain).trans (card_union_le _ _)
  have cFives : (fives Q).card = 3 := f3
  have big := EFLCritical.lt_card_of_bad H badH
  omega

/-- The requested exact profile is an immediate instance. -/
theorem m19_t16_f3_colorable (lin : Linear Q) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (p0 : count Q 2 = 0) (q0 : count Q 4 = 0)
    (f3 : count Q 5 = 3) : EFL13Completion.Colorable Q := by
  apply three_fives_triples_colorable lin _ f3
  intro L hL
  have h2 : L.card ≠ 2 := by
    intro h
    have m : L ∈ Q.filter (fun K => K.card = 2) := mem_filter.mpr ⟨hL,h⟩
    have hc := card_pos.mpr ⟨L,m⟩
    change 0 < count Q 2 at hc
    omega
  have h4 : L.card ≠ 4 := by
    intro h
    have m : L ∈ Q.filter (fun K => K.card = 4) := mem_filter.mpr ⟨hL,h⟩
    have hc := card_pos.mpr ⟨L,m⟩
    change 0 < count Q 4 at hc
    omega
  have := size L hL
  have := cap L hL
  omega


end EFL13Geometry

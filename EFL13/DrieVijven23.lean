module
public import EFL13.DrieVijven19
public import EFL13.M20.Telling
public import EFL13.F3Fives
@[expose] public section

namespace EFL13M23F3
open Finset EFL13Geometry
variable {Q : Family}

private def star (Q : Family) (x : Fin 13) : Family := Q.filter (fun L => x ∈ L)
private def pairs (Q : Family) := Q.filter (fun L => L.card = 2)
private def fives (Q : Family) := Q.filter (fun L => L.card = 5)
private def localPairs (Q : Family) (x : Fin 13) := (star Q x).filter (fun L => L.card = 2)
private def localFives (Q : Family) (x : Fin 13) := (star Q x).filter (fun L => L.card = 5)

private theorem local_budget (h : EFLLeeg15.Lineair Q)
    (ranks : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3 ∨ L.card = 5) (x : Fin 13) :
    2 * (star Q x).card + 2 * (localFives Q x).card = 12 + (localPairs Q x).card := by
  have eq : ∑ L ∈ star Q x, (L.card - 1 + if L.card = 2 then 1 else 0) =
      ∑ L ∈ star Q x, ((2 : Nat) + if L.card = 5 then 2 else 0) := by
    refine sum_congr rfl fun L hL => ?_
    rcases ranks L (mem_filter.mp hL).1 with hin | hin | hin <;> simp [hin]
  have budget := EFLLeeg15.graadL h x
  change (∑ L ∈ star Q x, (L.card - 1)) = 12 at budget
  rw [sum_add_distrib, sum_add_distrib, budget, ← sum_filter, ← sum_filter] at eq
  simp only [sum_const, nsmul_eq_mul, mul_one] at eq
  change 12 + (localPairs Q x).card = (star Q x).card * 2 + (localFives Q x).card * 2 at eq
  omega

private theorem fives_large (lin : Linear Q) (f3 : count Q 5 = 3) :
    12 ≤ ((fives Q).biUnion id).card := by
  have lin' : ∀ L ∈ fives Q, ∀ M ∈ fives Q, L ≠ M → (L ∩ M).card ≤ 1 :=
    fun L hL M hM hne => lin L (mem_filter.mp hL).1 M (mem_filter.mp hM).1 hne
  have b := EFLF3.sum_card_le_union (fives Q) lin'
  have e : (∑ L ∈ fives Q, L.card) = ∑ _L ∈ fives Q, 5 :=
    sum_congr rfl (fun L hL => (mem_filter.mp hL).2)
  rw [e, sum_const] at b
  have hc : (fives Q).card = 3 := f3
  rw [hc] at b
  norm_num at b
  omega

private theorem pair_degrees {x y : Fin 13} (ne : x ≠ y) (m : {x,y} ∈ Q)
    (p : count Q 2 ≤ 6) : (localPairs Q x).card + (localPairs Q y).card ≤ 7 := by
  have incl : localPairs Q x ∪ localPairs Q y ⊆ pairs Q := by
    intro L hL
    rcases mem_union.mp hL with hL | hL <;>
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hL).1).1, (mem_filter.mp hL).2⟩
  have inter : localPairs Q x ∩ localPairs Q y = {{x,y}} := by
    ext L
    simp only [localPairs, star, mem_inter, mem_filter, mem_singleton]
    constructor
    · rintro ⟨⟨⟨_, hx⟩, h2⟩, ⟨⟨_, hy⟩, _⟩⟩
      exact (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
        (by rw [h2, card_pair ne])).symm
    · rintro rfl
      exact ⟨⟨⟨m, by simp⟩, card_pair ne⟩, ⟨⟨m, by simp⟩, card_pair ne⟩⟩
  have hs := card_union_add_card_inter (localPairs Q x) (localPairs Q y)
  rw [inter, card_singleton] at hs
  have b := card_le_card incl
  change (pairs Q).card ≤ 6 at p
  omega

private theorem pair_neighbours (Q : Family) {x y : Fin 13} (m : {x,y} ∈ Q) :
    (EFLCritical.neighbors Q {x,y}).card + 2 ≤ (star Q x).card + (star Q y).card := by
  have sub : EFLCritical.neighbors Q {x,y} ⊆ ((star Q x).erase {x,y}) ∪ ((star Q y).erase {x,y}) := by
    intro L hL
    obtain ⟨hq, z, hz⟩ := mem_filter.mp hL
    obtain ⟨ha, hm⟩ := mem_inter.mp hz
    obtain ⟨hne, hl⟩ := mem_erase.mp hq
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_union_left _ (mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hl,hm⟩⟩)
    · rw [mem_singleton.mp ha] at hm
      exact mem_union_right _ (mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hl,hm⟩⟩)
  have a : {x,y} ∈ star Q x := mem_filter.mpr ⟨m, by simp⟩
  have b : {x,y} ∈ star Q y := mem_filter.mpr ⟨m, by simp⟩
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_erase_of_mem a, card_erase_of_mem b] at h
  have := card_pos.mpr ⟨_, a⟩
  have := card_pos.mpr ⟨_, b⟩
  omega

theorem pair_low (h : EFLLeeg15.Lineair Q)
    (ranks : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3 ∨ L.card = 5)
    (f3 : count Q 5 = 3) (p6 : count Q 2 ≤ 6)
    (M : Line) (m : M ∈ Q) (two : M.card = 2) : (EFLCritical.neighbors Q M).card ≤ 12 := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp two
  let U := (fives Q).biUnion id
  have large : 12 ≤ U.card := fives_large h.linear f3
  have outside : (univ \ U).card ≤ 1 := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin]
    omega
  have someFive : 1 ≤ (localFives Q x).card + (localFives Q y).card := by
    have xin (z : Fin 13) (hz : z ∈ U) : 1 ≤ (localFives Q z).card := by
      obtain ⟨L,hL,hzL⟩ := mem_biUnion.mp hz
      obtain ⟨hl,c5⟩ := mem_filter.mp hL
      exact card_pos.mpr ⟨L, mem_filter.mpr ⟨mem_filter.mpr ⟨hl,hzL⟩,c5⟩⟩
    by_cases hx : x ∈ U
    · have := xin x hx
      omega
    by_cases hy : y ∈ U
    · have := xin y hy
      omega
    have sub : ({x,y} : Line) ⊆ univ \ U :=
      insert_subset (mem_sdiff.mpr ⟨mem_univ _,hx⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hy⟩))
    have := card_le_card sub
    rw [card_pair ne] at this
    omega
  have bx := local_budget h ranks x
  have by' := local_budget h ranks y
  have p := pair_degrees ne m p6
  have dn := pair_neighbours Q m
  omega

/-- With three fives, no quads and at most six pair lines, remove every pair
line from the critical core and use the theorem for triples and fives. -/
theorem three_fives_at_most_six_pairs_colorable (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (p6 : count Q 2 ≤ 6) (q0 : count Q 4 = 0) (f3 : count Q 5 = 3) : EFL13Completion.Colorable Q := by
  have ranks (L : Line) (hL : L ∈ Q) : L.card = 2 ∨ L.card = 3 ∨ L.card = 5 := by
    have n4 : L.card ≠ 4 := by
      intro c4
      have m : L ∈ Q.filter (fun K => K.card = 4) := mem_filter.mpr ⟨hL,c4⟩
      have hc := card_pos.mpr ⟨L,m⟩
      change 0 < count Q 4 at hc
      omega
    have := size L hL
    have := cap L hL
    omega
  suffices color : EFLCritical.Colorable Q 13 by
    obtain ⟨c,bound,proper⟩ := color
    refine ⟨fun L => ⟨c L.val,bound _ L.property⟩, ?_⟩
    intro L M ne meet eq
    obtain ⟨x,hx,hy⟩ := meet
    exact proper _ L.property _ M.property (fun e => ne (Subtype.ext e))
      ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ (congrArg Fin.val eq)
  by_contra bad
  obtain ⟨H, sub, badH, _, critical⟩ := EFLCritical.critical_core Q bad
  let P := Q.filter (fun L => L.card ≠ 2)
  have subP : H ⊆ P := by
    intro L hL
    refine mem_filter.mpr ⟨sub hL, ?_⟩
    intro h2
    have neigh : EFLCritical.neighbors H L ⊆ EFLCritical.neighbors Q L := by
      intro M hM
      obtain ⟨hm,hmeet⟩ := mem_filter.mp hM
      obtain ⟨hne,hH⟩ := mem_erase.mp hm
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne,sub hH⟩,hmeet⟩
    have bd := (critical L hL).trans (card_le_card neigh)
    have low := pair_low (⟨size,lin,cover⟩ : EFLLeeg15.Lineair Q) ranks f3 p6 L (sub hL) h2
    omega
  have rankP (L : Line) (hL : L ∈ P) : L.card = 3 ∨ L.card = 5 :=
    (ranks L (mem_filter.mp hL).1).resolve_left (mem_filter.mp hL).2
  have fivesP : P.filter (fun L => L.card = 5) = Q.filter (fun L => L.card = 5) := by
    ext L
    simp only [P, mem_filter]
    constructor
    · rintro ⟨⟨hq,_⟩,c5⟩
      exact ⟨hq,c5⟩
    · rintro ⟨hq,c5⟩
      exact ⟨⟨hq,by omega⟩,c5⟩
  have fP : count P 5 = 3 := by
    change (P.filter (fun L => L.card = 5)).card = 3
    rw [fivesP]
    exact f3
  obtain ⟨c,proper⟩ := three_fives_triples_colorable
    (Q := P) (fun L hL M hM hne => lin L (mem_filter.mp hL).1 M (mem_filter.mp hM).1 hne)
    rankP fP
  apply badH
  let d (L : Line) : Nat := if hp : L ∈ P then (c ⟨L,hp⟩).val else 0
  refine ⟨d, ?_, ?_⟩
  · intro L hL
    simp only [d, dite_eq_left (subP hL)]
    exact (c ⟨L,subP hL⟩).isLt
  · intro L hL M hM ne meet eq
    simp only [d, dite_eq_left (subP hL), dite_eq_left (subP hM)] at eq
    obtain ⟨x,hx⟩ := meet
    exact proper ⟨L,subP hL⟩ ⟨M,subP hM⟩ (fun e => ne (congrArg Subtype.val e))
      ⟨x,(mem_inter.mp hx).1,(mem_inter.mp hx).2⟩ (Fin.ext eq)

/-- Exact residual profile at twenty-three lines. -/
theorem m23_p6_t14_q0_f3_colorable (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (p6 : count Q 2 = 6) (_t14 : count Q 3 = 14) (q0 : count Q 4 = 0) (f3 : count Q 5 = 3) :
    EFL13Completion.Colorable Q :=
  three_fives_at_most_six_pairs_colorable size lin cover cap p6.le q0 f3

#check @m23_p6_t14_q0_f3_colorable
end EFL13M23F3

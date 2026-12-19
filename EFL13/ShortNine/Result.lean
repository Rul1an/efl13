module
public import EFL13.ShortNine.Kernel
@[expose] public section

namespace EFLShortQuadNine
open Finset EFL13Geometry EFLF3

private theorem nbrs_sum {Q : Family} {L : Line} (hl : L ∈ Q) :
    (nbrs Q L).card ≤ ∑ x ∈ L, ((star Q x).card - 1) := by
  have inc : nbrs Q L ⊆ L.biUnion (fun x => (star Q x).erase L) := by
    intro M hM
    obtain ⟨hm,ne,x,hx⟩ := mem_filter.mp hM
    obtain ⟨xl,xm⟩ := mem_inter.mp hx
    exact mem_biUnion.mpr ⟨x,xl,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hm,xm⟩⟩⟩
  have b := (card_le_card inc).trans card_biUnion_le
  have e : (∑ x ∈ L, ((star Q x).erase L).card) = ∑ x ∈ L, ((star Q x).card - 1) :=
    sum_congr rfl (fun x hx => card_erase_of_mem (mem_filter.mpr ⟨hl,hx⟩))
  rwa [e] at b

private theorem nbrs_mono {Q S : Family} (sub : S ⊆ Q) (L : Line) :
    nbrs S L ⊆ nbrs Q L :=
  fun _ h => mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩

private theorem nbrs_le {S : Family} (L : Line) : (nbrs S L).card ≤ S.card :=
  card_le_card (filter_subset _ _)

private theorem pair_places {L : Line} (two : L.card = 2) {x : Fin 13} (hx : x ∈ L) :
    ∃ y, y ≠ x ∧ L = {x,y} := by
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (L.erase x).card = 1 by rw [card_erase_of_mem hx,two])
  have hy' : y ∈ L.erase x := hy ▸ mem_singleton_self y
  exact ⟨y,ne_of_mem_erase hy',by rw [← insert_erase hx,hy]⟩

private theorem small_pair {S : Family} {x y : Fin 13} (ne : x ≠ y)
    (hl : ({x,y} : Line) ∈ S) (bd : (star S x).card + (star S y).card ≤ 14) :
    (nbrs S {x,y}).card ≤ 12 := by
  have h := nbrs_sum hl
  rw [sum_insert (by simpa using ne),sum_singleton] at h
  have hx : 1 ≤ (star S x).card := card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨hl,by simp⟩⟩
  have hy : 1 ≤ (star S y).card := card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨hl,by simp⟩⟩
  omega

private def pairsAt (S : Family) (x : Fin 13) : Family :=
  (star S x).filter (·.card = 2)

private theorem low_pairs {Q S : Family}
    (bad : ∀ a b : Fin 13, ({a,b} : Line) ∈ S → a ≠ b → degree Q a + degree Q b ≤ 4)
    {x : Fin 13} (dx : degree Q x = 2) (small : (atMostTwo Q).card ≤ 6) :
    (pairsAt S x).card ≤ 5 := by
  have other (L : Line) (hl : L ∈ pairsAt S x) :
      ∃ y, y ≠ x ∧ L = {x,y} ∧ y ∈ atMostTwo Q := by
    obtain ⟨h,c⟩ := mem_filter.mp hl
    obtain ⟨ls,hx⟩ := mem_filter.mp h
    obtain ⟨y,ne,eq⟩ := pair_places c hx
    have sc := bad x y (eq ▸ ls) ne.symm
    exact ⟨y,ne,eq,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  choose! y hy using other
  have b : (pairsAt S x).card ≤ ((atMostTwo Q).erase x).card := by
    apply card_le_card_of_injOn y
    · intro L hl
      exact mem_erase.mpr ⟨(hy L hl).1,(hy L hl).2.2⟩
    · intro L hl M hm eq
      rw [(hy L hl).2.1,(hy M hm).2.1,eq]
  have hx2 : x ∈ atMostTwo Q := mem_filter.mpr ⟨mem_univ _,by omega⟩
  rw [card_erase_of_mem hx2] at b
  omega

private theorem low_star {Q S : Family} (rk : kinds Q) (sub : S ⊆ Q)
    {x : Fin 13} (dx : degree Q x = 2) (few : (pairsAt S x).card ≤ 5) :
    (star S x).card ≤ 7 := by
  have inc : star S x ⊆ pairsAt S x ∪ star (quads Q) x := by
    intro L h
    obtain ⟨ls,lx⟩ := mem_filter.mp h
    rcases rk L (sub ls) with two | four
    · exact mem_union_left _ (mem_filter.mpr ⟨h,two⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨sub ls,four⟩,lx⟩)
  have bd := (card_le_card inc).trans (card_union_le _ _)
  change _ ≤ (pairsAt S x).card + degree Q x at bd
  omega

private theorem quad_neighbors {Q S : Family} (rk : kinds Q) (sub : S ⊆ Q)
    (nq : count Q 4 = 9) {v : Fin 13}
    (pairsThrough : ∀ L ∈ S, L.card = 2 → v ∈ L)
    {L : Line} (ls : L ∈ S) (lc : L.card = 4) (avoids : v ∉ L) :
    (nbrs S L).card ≤ 12 := by
  have hq : L ∈ quads Q := mem_filter.mpr ⟨sub ls,lc⟩
  have inc : nbrs S L ⊆ (quads Q).erase L ∪ L.image (fun x => ({x,v} : Line)) := by
    intro M hm
    obtain ⟨ms,ne,⟨x,hx⟩⟩ := mem_filter.mp hm
    obtain ⟨xl,xm⟩ := mem_inter.mp hx
    rcases rk M (sub ms) with two | four
    · have vm := pairsThrough M ms two
      have xv : x ≠ v := fun e => avoids (e ▸ xl)
      have s : ({x,v} : Line) ⊆ M := insert_subset xm (singleton_subset_iff.mpr vm)
      have e : ({x,v} : Line) = M := eq_of_subset_of_card_le s (by rw [two,card_pair xv])
      exact mem_union_right _ (mem_image.mpr ⟨x,xl,e⟩)
    · exact mem_union_left _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨sub ms,four⟩⟩)
  have b := (card_le_card inc).trans (card_union_le _ _)
  have c := card_image_le (s := L) (f := fun x => ({x,v} : Line))
  rw [card_erase_of_mem hq] at b
  change _ ≤ count Q 4 - 1 + _ at b
  omega

theorem quad_nine_degenerate {Q : Family} (rk : kinds Q) (lin : Linear Q)
    (cover : Covers Q) (nq : count Q 4 = 9) : Degenerate 12 Q := by
  intro S sub hs
  by_cases good : ∃ x y : Fin 13, ({x,y} : Line) ∈ S ∧ x ≠ y ∧
      5 ≤ degree Q x + degree Q y
  · obtain ⟨x,y,h,ne,d⟩ := good
    have a := point_tally rk lin cover x
    have b := point_tally rk lin cover y
    exact ⟨{x,y},h,(card_le_card (nbrs_mono sub _)).trans (small_pair ne (sub h) (by omega))⟩
  have bad (a b : Fin 13) (h : ({a,b} : Line) ∈ S) (ne : a ≠ b) :
      degree Q a + degree Q b ≤ 4 := by
    by_contra!
    exact good ⟨a,b,h,ne,by omega⟩
  obtain ⟨fewLow,fewTwo⟩ := low_bounds rk lin cover nq
  by_cases med : ∃ x y : Fin 13, ({x,y} : Line) ∈ S ∧ x ≠ y ∧
      2 ≤ degree Q x ∧ 2 ≤ degree Q y
  · obtain ⟨x,y,h,ne,lo,hi⟩ := med
    have bd := bad _ _ h ne
    have dx : degree Q x = 2 := by omega
    have dy : degree Q y = 2 := by omega
    have a := low_star rk sub dx (low_pairs bad dx fewTwo)
    have b := low_star rk sub dy (low_pairs bad dy fewTwo)
    exact ⟨{x,y},h,small_pair ne h (by omega)⟩
  have meetLow (L : Line) (ls : L ∈ S) (lc : L.card = 2) :
      (L ∩ low Q).Nonempty := by
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp lc
    by_cases hx : x ∈ low Q
    · exact ⟨x,mem_inter.mpr ⟨by simp,hx⟩⟩
    by_cases hy : y ∈ low Q
    · exact ⟨y,mem_inter.mpr ⟨by simp,hy⟩⟩
    have a : 2 ≤ degree Q x := by
      by_contra!
      exact hx (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    have b : 2 ≤ degree Q y := by
      by_contra!
      exact hy (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    exact (med ⟨x,y,ls,ne,a,b⟩).elim
  by_cases noLow : low Q = ∅
  · have inc : S ⊆ quads Q := by
      intro L ls
      rcases rk L (sub ls) with h | h
      · have d := meetLow L ls h
        simp [noLow] at d
      · exact mem_filter.mpr ⟨sub ls,h⟩
    have b : S.card ≤ count Q 4 := card_le_card inc
    obtain ⟨L,ls⟩ := hs
    exact ⟨L,ls,by have := nbrs_le (S := S) L; omega⟩
  have one : (low Q).card = 1 := by
    have p := card_pos.mpr (nonempty_iff_ne_empty.mpr noLow)
    omega
  obtain ⟨v,hv⟩ := card_eq_one.mp one
  have through (L : Line) (ls : L ∈ S) (lc : L.card = 2) : v ∈ L := by
    obtain ⟨x,hx⟩ := meetLow L ls lc
    obtain ⟨lx,lo⟩ := mem_inter.mp hx
    have e : x = v := mem_singleton.mp (hv ▸ lo)
    exact e ▸ lx
  by_cases quadAway : ∃ L ∈ S, L.card = 4 ∧ v ∉ L
  · obtain ⟨L,ls,lc,away⟩ := quadAway
    exact ⟨L,ls,quad_neighbors rk sub nq through ls lc away⟩
  have inc : S ⊆ star Q v := by
    intro L ls
    refine mem_filter.mpr ⟨sub ls,?_⟩
    rcases rk L (sub ls) with h | h
    · exact through L ls h
    · by_contra no
      exact quadAway ⟨L,ls,h,no⟩
  have b := card_le_card inc
  have h := point_tally rk lin cover v
  obtain ⟨L,ls⟩ := hs
  exact ⟨L,ls,by have := nbrs_le (S := S) L; omega⟩

theorem m33_p24_t0_q9_f0_colorable (Q : Family)
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cover : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (t0 : count Q 3 = 0) (q9 : count Q 4 = 9) :
    EFL13Completion.Colorable Q := by
  have rank : kinds Q := by
    intro L hl
    have no : L.card ≠ 3 := by
      intro e
      have p : 0 < count Q 3 := card_pos.mpr ⟨L,mem_filter.mpr ⟨hl,e⟩⟩
      omega
    have := cap L hl
    have := size L hl
    omega
  exact subtype_colour (colour_of_degenerate (quad_nine_degenerate rank lin cover q9))

/-- The arithmetic profile of the four-point-line theorem. -/
theorem exact_profile {Q : Family} (rk : kinds Q) (lin : Linear Q) (cover : Covers Q)
    (q9 : count Q 4 = 9) : count Q 2 = 24 ∧ Q.card = 33 := by
  let P := Q.filter (·.card = 2)
  let A := quads Q
  have split : P ∪ A = Q := by
    ext L
    simp only [P,A,quads,mem_union,mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro l
      exact (rk L l).elim (fun h => .inl ⟨l,h⟩) (fun h => .inr ⟨l,h⟩)
  have pd : Disjoint P A := by
    apply disjoint_left.mpr
    intro L hp hq
    have := (mem_filter.mp hp).2
    have := (mem_filter.mp hq).2
    omega
  have pc := pair_count Q lin cover
  rw [← split,sum_union pd] at pc
  have pe : ∑ L ∈ P, L.card.choose 2 = ∑ _L ∈ P, 1 := by
    refine sum_congr rfl fun L lp => by rw [(mem_filter.mp lp).2]; decide
  have qe : ∑ L ∈ A, L.card.choose 2 = ∑ _L ∈ A, 6 := by
    refine sum_congr rfl fun L lq => by rw [(mem_filter.mp lq).2]; decide
  rw [pe,qe,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,Nat.cast_id] at pc
  have ct := card_union_of_disjoint pd
  rw [split] at ct
  change count Q 2 * 1 + count Q 4 * 6 = 78 at pc
  change Q.card = count Q 2 + count Q 4 at ct
  omega

private def witnessCore : Family :=
  {{0,1,2,3}, {0,4,5,6}, {0,7,8,9}, {1,4,7,10}, {1,5,8,11},
   {2,4,9,11}, {2,6,8,10}, {3,5,9,10}, {3,6,7,11}}

set_option maxRecDepth 8192 in
/-- The exact profile is realized. Point twelve lies on no quad in this witness. -/
theorem exact_profile_realized :
    ∃ Q : Family, Linear Q ∧ Covers Q ∧ kinds Q ∧ count Q 2 = 24 ∧ count Q 4 = 9 := by
  let Q := EFL13Completion.completion witnessCore
  have little : ∀ L ∈ witnessCore, ∀ M ∈ witnessCore,
      decide (L ≠ M → (L ∩ M).card ≤ 1) = true := by
    simp only [witnessCore,forall_mem_insert,mem_singleton,forall_eq]
    repeat' apply And.intro
    all_goals decide +kernel
  have lin : Linear witnessCore := by
    intro L hL M hM ne
    exact of_decide_eq_true (little L hL M hM) ne
  have rank : kinds Q := by
    intro L h
    change L ∈ witnessCore ∪ EFL13Completion.missing witnessCore at h
    rcases mem_union.mp h with hW | added
    · right
      exact (show ∀ L ∈ witnessCore, L.card = 4 by decide +kernel) L hW
    · exact Or.inl (EFL13Completion.mem_missing.mp added).1
  have sizes : ∀ L ∈ witnessCore, L.card = 4 := by decide +kernel
  have eq : Q.filter (·.card = 4) = witnessCore := by
    ext L
    constructor
    · intro h
      obtain ⟨hQ,h4⟩ := mem_filter.mp h
      change L ∈ witnessCore ∪ EFL13Completion.missing witnessCore at hQ
      rcases mem_union.mp hQ with old | new
      · exact old
      · have := (EFL13Completion.mem_missing.mp new).1
        omega
    · intro h
      exact mem_filter.mpr ⟨EFL13Completion.subset_completion _ h,sizes L h⟩
  have q9 : count Q 4 = 9 := by rw [count,eq]; decide +kernel
  have con := EFL13Completion.linear_completion lin
  have cov := EFL13Completion.covers_completion witnessCore
  exact ⟨Q,con,cov,rank,(exact_profile rank con cov q9).1,q9⟩

end EFLShortQuadNine

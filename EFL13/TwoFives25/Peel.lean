module
public import EFL13.TwoFives23.Heavy
public import EFL13.TwoFives25.Graph
public import EFL13.F3Colour
public import Mathlib.Tactic.IntervalCases
@[expose] public section

namespace EFLTwoFivesM25
open Finset EFL13Geometry EFLF3 EFLTwoFivesM23

private def nonpairs (Q : Family) : Family := Q.filter (3 ≤ ·.card)
private def number (Q : Family) (x : Fin 13) (k : ℕ) : ℕ := count (star Q x) k

private theorem four_sizes {A : Family}
    (size : ∀ L ∈ A, 2 ≤ L.card) (cap : ∀ L ∈ A, L.card ≤ 5) (f : ℕ → ℕ) :
    ∑ L ∈ A, f L.card =
      count A 2 * f 2 + count A 3 * f 3 + count A 4 * f 4 + count A 5 * f 5 := by
  classical
  have one (L : Line) (hL : L ∈ A) :
      f L.card = (if L.card = 2 then f 2 else 0) + (if L.card = 3 then f 3 else 0) +
        (if L.card = 4 then f 4 else 0) + (if L.card = 5 then f 5 else 0) := by
    have lo := size L hL
    have hi := cap L hL
    interval_cases L.card <;> simp
  rw [sum_congr rfl one, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← sum_filter, ← sum_filter, ← sum_filter, ← sum_filter]
  simp [count]

private theorem nonpairs_count {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (x : Fin 13) :
    (star (nonpairs Q) x).card = number Q x 3 + number Q x 4 + number Q x 5 := by
  have eq := four_sizes (A := star Q x) (fun L hL => size L (mem_filter.mp hL).1)
    (fun L hL => cap L (mem_filter.mp hL).1) (fun k => if 3 ≤ k then 1 else 0)
  rw [← sum_filter] at eq
  have filters : (star Q x).filter (3 ≤ ·.card) = star (nonpairs Q) x := by
    ext L
    simp [EFLTwoFivesM23.star,nonpairs,filter_filter,and_comm]
  simpa [filters,number] using eq

private theorem long_count {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (x : Fin 13) :
    (star (long Q) x).card = number Q x 4 + number Q x 5 := by
  have eq := four_sizes (A := star Q x) (fun L hL => size L (mem_filter.mp hL).1)
    (fun L hL => cap L (mem_filter.mp hL).1) (fun k => if 4 ≤ k then 1 else 0)
  rw [← sum_filter] at eq
  have filters : (star Q x).filter (4 ≤ ·.card) = star (long Q) x := by
    ext L
    simp [EFLTwoFivesM23.star,long,filter_filter,and_comm]
  simpa [filters,number] using eq

private theorem local_weights {Q : Family} (h : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (x : Fin 13) :
    number Q x 2 + 2 * number Q x 3 + 3 * number Q x 4 + 4 * number Q x 5 = 12 := by
  have tally := EFLLeeg15.graadL h x
  change (∑ L ∈ star Q x, (L.card - 1)) = 12 at tally
  rw [four_sizes (A := star Q x) (fun L hL => h.size L (mem_filter.mp hL).1)
    (fun L hL => cap L (mem_filter.mp hL).1) (· - 1)] at tally
  simp only [number]
  omega

private theorem number_le (Q : Family) (x : Fin 13) (k : ℕ) : number Q x k ≤ count Q k := by
  apply card_le_card
  intro L l
  obtain ⟨h,r⟩ := mem_filter.mp l
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,r⟩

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

def pairLines (S : Family) : Family := S.filter (·.card = 2)
def fivePoints (Q : Family) : Line := (Q.filter (·.card = 5)).biUnion id

theorem fivePoints_large {Q : Family} (lin : Linear Q) (f : count Q 5 = 2) :
    9 ≤ (fivePoints Q).card := by
  obtain ⟨A,B,ne,h⟩ := card_eq_two.mp f
  change Q.filter (·.card = 5) = {A,B} at h
  obtain ⟨aQ,a5⟩ := mem_filter.mp (h ▸ mem_insert_self A {B})
  obtain ⟨bQ,b5⟩ := mem_filter.mp (h ▸ mem_insert_of_mem (mem_singleton_self B))
  have cap := lin A aQ B bQ ne
  have values := card_union_add_card_inter A B
  simp [fivePoints,h]
  omega

private theorem deg_eq {Q : Family} (x : Fin 13) :
    EFLThreeFivesM25.deg (pairLines Q) x = number Q x 2 := by
  simp [EFLThreeFivesM25.deg,EFLThreeFivesM25.incident,pairLines,number,count,EFLTwoFivesM23.star,filter_filter,and_comm]

private theorem five_point_weight (Q : Family) (x : Fin 13) :
    (if x ∈ fivePoints Q then 1 else 0) ≤ number Q x 5 := by
  split
  next hx =>
    obtain ⟨L,hL,hxL⟩ := mem_biUnion.mp hx
    obtain ⟨lQ,c⟩ := mem_filter.mp hL
    exact card_pos.mpr ⟨L,mem_filter.mpr ⟨mem_filter.mpr ⟨lQ,hxL⟩,c⟩⟩
  next => exact Nat.zero_le _

private theorem endpoint_bound {Q H : Family} (h : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (sub : H ⊆ Q) (x : Fin 13) :
    (star H x).card + (if x ∈ fivePoints Q then 1 else 0) ≤
      6 + EFLThreeFivesM25.deg (pairLines H) x / 2 := by
  have inc : star H x ⊆ star (pairLines H) x ∪ star (nonpairs Q) x := by
    intro L hL
    obtain ⟨hh,hx⟩ := mem_filter.mp hL
    by_cases c : L.card = 2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hh,c⟩,hx⟩)
    · have sz := h.size L (sub hh)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨sub hh,by omega⟩,hx⟩)
  have bd := (card_le_card inc).trans (card_union_le _ _)
  change _ ≤ EFLThreeFivesM25.deg (pairLines H) x + _ at bd
  rw [nonpairs_count h.size cap] at bd
  have dmono : EFLThreeFivesM25.deg (pairLines H) x ≤ number Q x 2 := by
    rw [← deg_eq]
    exact card_le_card (filter_subset_filter _ (filter_subset_filter _ sub))
  have loc := local_weights h cap x
  have fx := five_point_weight Q x
  omega

theorem weighted_neighbors {Q H : Family} (h : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (sub : H ⊆ Q)
    {x y : Fin 13} (ne : x ≠ y) (hl : ({x,y} : Line) ∈ H)
    (light : EFLThreeFivesM25.deg (pairLines H) x / 2 + EFLThreeFivesM25.deg (pairLines H) y / 2 ≤
      2 + (if x ∈ fivePoints Q then 1 else 0) + (if y ∈ fivePoints Q then 1 else 0)) :
    (nbrs H {x,y}).card ≤ 12 := by
  have b := nbrs_sum hl
  rw [sum_insert (by simpa using ne),sum_singleton] at b
  have gx : 0 < (star H x).card := card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨hl,by simp⟩⟩
  have gy : 0 < (star H y).card := card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨hl,by simp⟩⟩
  have hx := endpoint_bound h cap sub x
  have hy := endpoint_bound h cap sub y
  omega

private theorem light_neighbors {Q : Family} (h : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (q : count Q 4 = 1) {L : Line}
    (hl : L ∈ Q) (c : L.card = 3) (light : 3 ≤ score (long Q) L) :
    (nbrs (nonpairs Q) L).card ≤ 12 := by
  have hln : L ∈ nonpairs Q := mem_filter.mpr ⟨hl,by omega⟩
  have point (x : Fin 13) (hx : x ∈ L) :
      (star (nonpairs Q) x).card - 1 + (star (long Q) x).card ≤ 5 := by
    have hw := local_weights h cap x
    have qle := number_le Q x 4
    have pos : 1 ≤ (star (nonpairs Q) x).card := card_pos.mpr ⟨L,mem_filter.mpr ⟨hln,hx⟩⟩
    rw [nonpairs_count h.size cap] at pos ⊢
    rw [long_count h.size cap]
    omega
  have b := sum_le_sum point
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,c] at b
  have n := nbrs_sum hln
  change 3 ≤ ∑ x ∈ L, (star (long Q) x).card at light
  omega

theorem colour_of_normalized_seven {Q : Family} (h : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (pairs : count Q 2 ≤ 7) (q : count Q 4 = 1) (f : count Q 5 = 2)
    (i : Fin 6) (shape : long Q = model i) :
    ∃ c : ↥Q → Fin 13, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  apply subtype_colour
  apply colour_of_degenerate
  intro S sub hs
  by_cases somepair : (pairLines S).Nonempty
  · have small : (pairLines S).card ≤ 7 := (card_le_card (filter_subset_filter _ sub)).trans pairs
    obtain ⟨x,y,ne,hl,light⟩ := light_weighted_edge
      (H := pairLines S) (F := fivePoints Q) (fun _ hm => (mem_filter.mp hm).2)
      small (fivePoints_large h.linear f) somepair
    have hm := (mem_filter.mp hl).1
    exact ⟨{x,y},hm,weighted_neighbors h cap sub ne hm light⟩
  have non : S ⊆ nonpairs Q := by
    intro L ls
    have lo := h.size L (sub ls)
    have ne : L.card ≠ 2 := fun c => somepair ⟨L,mem_filter.mpr ⟨ls,c⟩⟩
    exact mem_filter.mpr ⟨sub ls,by omega⟩
  by_cases somelight : ∃ L ∈ S, L.card = 3 ∧ 3 ≤ score (long Q) L
  · obtain ⟨L,ls,c,sc⟩ := somelight
    exact ⟨L,ls,(card_le_card (nbrs_mono non L)).trans (light_neighbors h cap q (sub ls) c sc)⟩
  have rem : S ⊆ long Q ∪ heavy Q := by
    intro L ls
    by_cases large : 4 ≤ L.card
    · exact mem_union_left _ (mem_filter.mpr ⟨sub ls,large⟩)
    · have lo := (mem_filter.mp (non ls)).2
      have lc : L.card = 3 := by omega
      have sc : score (long Q) L ≤ 2 := by
        by_contra!
        exact somelight ⟨L,ls,lc,by omega⟩
      exact mem_union_right _ (mem_filter.mpr ⟨sub ls,lc,sc⟩)
  have hb := heavy_bound h.linear i shape
  have hc : (long Q).card = 3 := shape ▸ model_card i
  have small := (card_le_card rem).trans (card_union_le _ _)
  obtain ⟨L,ls⟩ := hs
  have b := card_le_card (filter_subset (fun M => M ≠ L ∧ (L ∩ M).Nonempty) S)
  exact ⟨L,ls,by change (nbrs S L).card ≤ S.card at b; omega⟩

end EFLTwoFivesM25

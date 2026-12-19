module
public import EFL13.FiveReserveBridge
@[expose] public section

namespace SixCaps
open Finset Six

theorem spend_ge {X : Line} {S Z : Fam} (g : Good X S) (sub : Z ⊆ S) : Z.card * 2 ≤ spend Z := by
  simpa [spend] using sum_le_sum (s := Z) (f := fun _ => 2)
    (fun L hL => min_weight (g.length L (sub hL)))

theorem distinct_of_disjoint {B C : Line} (size : 2 ≤ B.card) (dis : Disjoint B C) : B ≠ C := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
  exact fun eq => disjoint_left.mp dis hx (eq ▸ hx)

theorem overlap_one {X : Line} {S : Fam} (g : Good X S) {L B : Line}
    (hL : L ∈ S) (hB : B ∈ S) (ne : L ≠ B) (meet : ¬ Disjoint L B) :
    (L ∩ B).card = 1 := by
  apply le_antisymm
  · apply card_le_one.mpr
    intro x hx y hy
    by_contra diff
    exact ne (g.pair _ hL _ hB _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1
      (mem_inter.mp hx).2 (mem_inter.mp hy).2 diff)
  · exact card_pos.mpr (not_disjoint_iff_nonempty_inter.mp meet)

theorem finish {X : Line} {S Z : Fam} (g : Good X S) (seven : X.card = 7)
    (inside : ∀ L ∈ S, L ⊆ X) (sub : Z ⊆ S) (apart : Apart Z)
    (hole : HasHole X (S \ Z)) (cheap : spend (S \ Z) ≤ 10)
    (noFive : ¬ FiveCase X (S \ Z)) : Reservation X S :=
  ⟨Z,sub,apart,(caps_or_five (restrict_good g sdiff_subset) seven
    (fun L hL => inside L (mem_sdiff.mp hL).1) hole cheap).resolve_right noFive⟩

theorem finish_three {X : Line} {S Z : Fam} (g : Good X S) (seven : X.card = 7)
    (inside : ∀ L ∈ S, L ⊆ X) (budget : spend S ≤ 14)
    (sub : Z ⊆ S) (apart : Apart Z) (three : Z.card = 3)
    (hole : HasHole X (S \ Z)) : Reservation X S := by
  have lower := spend_ge g sub
  have split := spend_sdiff sub
  apply finish g seven inside sub apart hole (by omega)
  intro five
  have := five_spend five
  omega

theorem reserve_leaf_star {X : Line} {S : Fam} (g : Good X S) (seven : X.card = 7)
    {x : P} (hx : x ∈ X) {B : Line} (hB : B ∈ S) (sizeB : B.card = 2) (hxB : x ∈ B)
    (chosen : ∀ L ∈ S, x ∈ L → L = B)
    (all : ∀ L ∈ S, ¬ Disjoint B L) : Reservation X S := by
  have one : (B.erase x).card = 1 := by rw [card_erase_of_mem hxB,sizeB]
  obtain ⟨y,eq⟩ := card_eq_one.mp one
  have bEq : B = {x,y} := by rw [← insert_erase hxB,eq]
  have hole : HasHole X (S \ {B}) := hole_of_removal hx
    (fun L hL hxL => mem_singleton.mpr (chosen L hL hxL))
  refine ⟨{B},singleton_subset_iff.mpr hB,by simp [Apart],?_⟩
  apply caps_of_star (restrict_good g sdiff_subset) seven hole y
  intro L hl
  obtain ⟨hL,ne⟩ := mem_sdiff.mp hl
  obtain ⟨p,hp⟩ := not_disjoint_iff_nonempty_inter.mp (all L hL)
  obtain ⟨inB,inL⟩ := mem_inter.mp hp
  rw [bEq] at inB
  rcases (show p = x ∨ p = y by simpa using inB) with rfl | rfl
  · exact (ne (mem_singleton.mpr (chosen L hL inL))).elim
  · exact inL

/-- Whenever there is an ordinary line of size at least three, all sparse
configurations of weight at most fourteen admit a valid reservation. -/
theorem reserve_mixed {X : Line} {S : Fam} (g : Good X S) (seven : X.card = 7)
    (inside : ∀ L ∈ S, L ⊆ X) (budget : spend S ≤ 14)
    (sparse : ∃ x ∈ X, (star S x).card ≤ 1) (long : ∃ L ∈ S, 3 ≤ L.card) :
    Reservation X S := by
  obtain ⟨x,hx,deg⟩ := sparse
  obtain ⟨B,hB,pick,leafOrLong⟩ :
      ∃ B ∈ S, (∀ L ∈ S, x ∈ L → L = B) ∧ (x ∈ B ∨ 3 ≤ B.card) := by
    by_cases leaf : (star S x).Nonempty
    · obtain ⟨B,h⟩ := leaf
      obtain ⟨hB,hxB⟩ := mem_filter.mp h
      exact ⟨B,hB,fun E hE hxE => card_le_one.mp deg E (mem_filter.mpr ⟨hE,hxE⟩) B h,Or.inl hxB⟩
    · obtain ⟨B,hB,big⟩ := long
      exact ⟨B,hB,fun E hE hxE => (leaf ⟨E,mem_filter.mpr ⟨hE,hxE⟩⟩).elim,Or.inr big⟩
  by_cases companion : ∃ C ∈ S, Disjoint B C
  · obtain ⟨C,hC,dis⟩ := companion
    have ne := distinct_of_disjoint (g.length B hB) dis
    let Z : Fam := {B,C}
    have sub : Z ⊆ S := insert_subset hB (singleton_subset_iff.mpr hC)
    have hole : HasHole X (S \ Z) :=
      hole_of_removal hx (fun L hL hxL => (pick L hL hxL).symm ▸ (show B ∈ Z by simp [Z]))
    have split := spend_sdiff sub
    have sZ : spend Z = weight B + weight C := by simp [spend,Z,ne]
    have wB := min_weight (g.length B hB)
    have wC := min_weight (g.length C hC)
    refine finish g seven inside sub (apart_pair dis) hole (by omega) ?_
    intro five
    have full := five_spend five
    obtain ⟨E,hE,big⟩ := long
    have eB : E ≠ B := by
      intro eq
      have costly := long_weight (eq ▸ big)
      change 4 ≤ weight B at costly
      omega
    have eC : E ≠ C := by
      intro eq
      have costly := long_weight (eq ▸ big)
      change 4 ≤ weight C at costly
      omega
    obtain ⟨Y,_,_,_,onlyPairs,_⟩ := five
    have h : E ∈ S \ Z := mem_sdiff.mpr ⟨hE,by simp [Z,eB,eC]⟩
    have := (onlyPairs E h).2
    omega
  · have all : ∀ L ∈ S, ¬ Disjoint B L := fun L hL dis => companion ⟨L,hL,dis⟩
    by_cases bigB : 3 ≤ B.card
    · have sub : ({B} : Fam) ⊆ S := singleton_subset_iff.mpr hB
      have cost := long_weight bigB
      have split := spend_sdiff sub
      have singletonSpend : spend {B} = weight B := by simp [spend]
      have hole : HasHole X (S \ {B}) :=
        hole_of_removal hx (fun L hL hxL => mem_singleton.mpr (pick L hL hxL))
      refine finish g seven inside sub (by simp [Apart]) hole (by omega) ?_
      intro five
      apply five_no_transversal (A := B) five
      intro L hL
      obtain ⟨hL,ne⟩ := mem_sdiff.mp hL
      exact overlap_one g hL hB (fun e => ne (mem_singleton.mpr e)) (fun d => all L hL d.symm)
    · have pair : B.card = 2 := by have := g.length B hB; omega
      exact reserve_leaf_star g seven hx hB pair (leafOrLong.resolve_right bigB) pick all

end SixCaps

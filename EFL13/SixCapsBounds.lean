module
public import EFL13.SixCapsBridge
@[expose] public section

namespace SixCaps
open Finset Six

def spend (S : Fam) : ℕ := ∑ L ∈ S, weight L
def HasHole (X : Line) (S : Fam) : Prop := ∃ x ∈ X, (star S x).card = 0

def FiveCase (X : Line) (S : Fam) : Prop :=
  ∃ Y ⊆ X, Y.card = 5 ∧ S.card = 5 ∧ (∀ L ∈ S, L ⊆ Y ∧ L.card = 2) ∧
    ∀ x ∈ Y, (star S x).card = 2

theorem restrict_good {X : Line} {F R : Fam} (g : Good X F) (sub : R ⊆ F) : Good X R :=
  ⟨fun L l M m => g.pair L (sub l) M (sub m),
   fun L l => g.inside L (sub l),fun L l => g.length L (sub l)⟩

theorem apart_insert {A : Line} {Z : Fam} (ap : Apart Z)
    (dis : ∀ L ∈ Z, Disjoint A L) : Apart (insert A Z) := by
  intro L hl M hm x hx hy
  rcases mem_insert.mp hl with hL | hL <;> rcases mem_insert.mp hm with hM | hM
  · exact hL.trans hM.symm
  · exact (disjoint_left.mp (dis M hM) (hL ▸ hx) hy).elim
  · exact (disjoint_left.mp (dis L hL) (hM ▸ hy) hx).elim
  · exact ap L hL M hM x hx hy

theorem apart_pair {A B : Line} (dis : Disjoint A B) : Apart {A,B} :=
  apart_insert (by simp [Apart]) (by simpa)

theorem hole_of_removal {X : Line} {S Z : Fam} {x : P} (hx : x ∈ X)
    (taken : ∀ L ∈ S, x ∈ L → L ∈ Z) : HasHole X (S \ Z) := by
  refine ⟨x,hx,card_eq_zero.mpr ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro E hE
  obtain ⟨h,ex⟩ := mem_filter.mp hE
  exact (mem_sdiff.mp h).2 (taken E (mem_sdiff.mp h).1 ex)

theorem spend_sdiff {S Z : Fam} (sub : Z ⊆ S) :
    spend (S \ Z) + spend Z = spend S :=
  sum_sdiff sub

theorem min_weight {L : Line} (size : 2 ≤ L.card) : 2 ≤ weight L := by
  have n := Nat.choose_le_choose 2 size
  change 1 ≤ L.card.choose 2 at n
  unfold weight
  omega

theorem long_weight {L : Line} (size : 3 ≤ L.card) : 4 ≤ weight L := by
  have n := Nat.choose_le_choose 2 size
  change 3 ≤ L.card.choose 2 at n
  unfold weight
  omega

theorem spend_pairs {S : Fam} (pairs : ∀ L ∈ S, L.card = 2) : spend S = S.card * 2 := by
  unfold spend
  have each (L) (hl : L ∈ S) : weight L = 2 := by rw [weight,pairs L hl]; decide
  rw [sum_congr rfl each]
  simp

private theorem high_one {X : Line} {S : Fam} (seven : X.card = 7) (hole : HasHole X S) :
    (high X S 1).card ≤ 6 := by
  obtain ⟨x,hx,miss⟩ := hole
  have sub : high X S 1 ⊆ X.erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_,(mem_filter.mp hy).1⟩
    rintro rfl
    have d := (mem_filter.mp hy).2
    omega
  have le := card_le_card sub
  have sz := card_erase_add_one hx
  omega

private theorem inter_incidence (Y : Line) (S : Fam) :
    ∑ y ∈ Y, (star S y).card = ∑ L ∈ S, width Y L := by
  have eq (L : Line) : L ∩ Y = Y.filter (fun y => y ∈ L) := by ext; simp [and_comm]
  simp only [Six.star,width,eq,card_eq_sum_ones,sum_filter]
  rw [sum_comm]

private theorem pairBound {X Y : Line} {S : Fam} (g : Good X S) :
    ∑ L ∈ S, (width Y L).choose 2 ≤ Y.card.choose 2 := by
  let pairs (L : Line) := (L ∩ Y).powersetCard 2
  have apart : (S : Set Line).PairwiseDisjoint pairs := by
    intro L hL M hM ne
    apply disjoint_left.mpr
    intro E hE hE'
    obtain ⟨ls,sz⟩ := mem_powersetCard.mp hE
    have ms := (mem_powersetCard.mp hE').1
    obtain ⟨x,hx,y,hy,diff⟩ := one_lt_card.mp (show 1 < E.card by omega)
    exact ne (g.pair _ hL _ hM _ (mem_inter.mp (ls hx)).1 _ (mem_inter.mp (ls hy)).1
      (mem_inter.mp (ms hx)).1 (mem_inter.mp (ms hy)).1 diff)
  have sub : S.biUnion pairs ⊆ Y.powersetCard 2 := by
    intro E hE
    obtain ⟨L,_,hL⟩ := mem_biUnion.mp hE
    obtain ⟨ls,sz⟩ := mem_powersetCard.mp hL
    exact mem_powersetCard.mpr ⟨fun _ h => (mem_inter.mp (ls h)).2, sz⟩
  have h := card_le_card sub
  rw [card_biUnion apart] at h
  simpa [pairs,width,card_powersetCard] using h

/-- At residual weight ten with a hole, the only possible violation is
five pair lines, two-regular on their five active vertices. -/
theorem caps_or_five {X : Line} {S : Fam} (g : Good X S) (seven : X.card = 7)
    (inside : ∀ L ∈ S, L ⊆ X) (hole : HasHole X S) (cheap : spend S ≤ 10) :
    Caps X S ∨ FiveCase X S := by
  have less (L) (hL : L ∈ S) : 2 ≤ weight L :=
    min_weight (g.length _ hL)
  have minSpend : S.card * 2 ≤ spend S := by
    simpa [spend] using sum_le_sum less
  have few : S.card ≤ 5 := by omega
  have large (r k : ℕ) (h : k ≤ (high X S r).card) :
      k*r ≤ 5 + k.choose 2 := by
    obtain ⟨Y,ys,sz⟩ := exists_subset_card_eq h
    have a : Y.card * r ≤ ∑ y ∈ Y, (star S y).card := by
      simpa using sum_le_sum (s := Y) (fun y hy => (mem_filter.mp (ys hy)).2)
    rw [inter_incidence,sz] at a
    have each (L) (hL : L ∈ S) : width Y L ≤ 1 + (width Y L).choose 2 := by
      have w := (card_le_card (inter_subset_left : L ∩ Y ⊆ L)).trans
        ((card_le_card (inside _ hL)).trans seven.le)
      have arith : ∀ k : Fin 8, k.val ≤ 1+k.val.choose 2 := by decide +kernel
      exact arith ⟨width Y L,by unfold width; omega⟩
    have b := sum_le_sum each
    have c := pairBound (Y := Y) g
    rw [sz] at c
    simp only [sum_add_distrib,← card_eq_sum_ones] at b
    omega
  have three : (high X S 3).card ≤ 2 := by
    by_contra! h
    exact (by decide : ¬ 3*3 ≤ 5 + Nat.choose 3 2) (large 3 3 h)
  have four : (high X S 4).card ≤ 1 := by
    by_contra! h
    exact (by decide : ¬ 2*4 ≤ 5 + Nat.choose 2 2) (large 4 2 h)
  by_cases two : (high X S 2).card ≤ 4
  · exact Or.inl ⟨high_one seven hole,two,three,four⟩
  right
  let Y := high X S 2
  let earn (x : P) := if x ∈ Y then 2 else 0
  have ysub : Y ⊆ X := filter_subset _ _
  have each (L) (hL : L ∈ S) : L.card ≤ weight L := by
    have arith : ∀ k : Fin 8, 2 ≤ k.val → k.val ≤ 1 + k.val.choose 2 := by decide +kernel
    have w := (card_le_card (inside L hL)).trans seven.le
    exact arith ⟨L.card,by omega⟩ (g.length L hL)
  have sumSizes : (∑ L ∈ S, L.card) ≤ spend S := sum_le_sum each
  have inc : ∑ x ∈ X, (star S x).card = ∑ L ∈ S, L.card := SixCycle.incidence X S inside
  have earnSum : ∑ x ∈ X, earn x = Y.card * 2 := by
    have eq : X.filter (fun x => x ∈ Y) = Y := by
      ext x
      exact ⟨fun h => (mem_filter.mp h).2,fun hy => mem_filter.mpr ⟨ysub hy,hy⟩⟩
    unfold earn
    rw [← sum_filter,eq]
    simp
  have pay (x) (_ : x ∈ X) : earn x ≤ (star S x).card := by
    by_cases h : x ∈ Y
    · simpa [earn,h] using (mem_filter.mp h).2
    · simp [earn,h]
  have le := sum_le_sum pay
  rw [earnSum,inc] at le
  have yCard : Y.card = 5 := by change ¬ Y.card ≤ 4 at two; omega
  have degree (x) (hx : x ∈ X) : (star S x).card = earn x := by
    by_contra h
    have strict := sum_lt_sum pay ⟨x,hx,show earn x < (star S x).card by have := pay x hx; omega⟩
    rw [earnSum,inc] at strict
    omega
  have pair (L) (hL : L ∈ S) : L.card = 2 := by
    by_contra h
    have arith : ∀ k : Fin 8, 3 ≤ k.val → k.val < 1 + k.val.choose 2 := by decide +kernel
    have w := (card_le_card (inside L hL)).trans seven.le
    have lower : 3 ≤ L.card := by have := g.length L hL; omega
    have d : L.card < weight L := arith ⟨L.card,by omega⟩ lower
    have strict : (∑ L ∈ S, L.card) < spend S := sum_lt_sum each ⟨L,hL,d⟩
    omega
  have card : S.card = 5 := by have := spend_pairs pair; omega
  refine ⟨Y,ysub,yCard,card,?_,?_⟩
  · intro L hL
    refine ⟨?_,pair L hL⟩
    intro x hx
    by_contra h
    have n : 0 < (star S x).card := card_pos.mpr ⟨L,mem_filter.mpr ⟨hL,hx⟩⟩
    have d := degree x (inside L hL hx)
    have zero : earn x = 0 := ite_eq_right h
    rw [zero] at d
    omega
  · intro x hx
    simpa [earn,hx] using degree x (ysub hx)

theorem caps_of_star {X : Line} {S : Fam} (g : Good X S) (seven : X.card = 7)
    (hole : HasHole X S) (y : P) (common : ∀ L ∈ S, y ∈ L) : Caps X S := by
  have sub (r : ℕ) (hr : 2 ≤ r) : high X S r ⊆ {y} := by
    intro x hx
    by_contra h
    have ne : x ≠ y := by simpa using h
    have atMost : (star S x).card ≤ 1 := card_le_one.mpr (fun L hL M hM =>
      g.pair L (mem_filter.mp hL).1 M (mem_filter.mp hM).1 x (mem_filter.mp hL).2
        y (common L (mem_filter.mp hL).1) (mem_filter.mp hM).2 (common M (mem_filter.mp hM).1) ne)
    have d := (mem_filter.mp hx).2
    omega
  have bound (r) (hr : 2 ≤ r) : (high X S r).card ≤ 1 :=
    (card_le_card (sub r hr)).trans (by simp)
  exact ⟨high_one seven hole,(bound 2 (by decide)).trans (by decide),
    (bound 3 (by decide)).trans (by decide),bound 4 (by decide)⟩

/-- In a two-regular five-edge obstruction, a line cannot meet every edge exactly once. -/
theorem five_no_transversal {X A : Line} {S : Fam} (five : FiveCase X S)
    (hits : ∀ L ∈ S, (L ∩ A).card = 1) : False := by
  obtain ⟨Y,_,_,sz,inside,degree⟩ := five
  have eq₁ : ∑ L ∈ S, width (Y ∩ A) L = S.card := by
    have eq (L) (hl : L ∈ S) : L ∩ (Y ∩ A) = L ∩ A := by
      ext x
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(inside L hl).1 h.1,h.2⟩⟩
    calc
      _ = ∑ _L ∈ S, (1 : ℕ) := sum_congr rfl (fun L hl => by rw [width,eq L hl,hits L hl])
      _ = S.card := by simp
  have eq₂ : ∑ x ∈ Y ∩ A, (star S x).card = (Y ∩ A).card * 2 := by
    calc
      _ = ∑ _x ∈ Y ∩ A, (2 : ℕ) := sum_congr rfl (fun x hx => degree x (mem_inter.mp hx).1)
      _ = _ := by simp
  rw [inter_incidence,eq₁,sz] at eq₂
  omega

end SixCaps

module
public import EFL13.CycleData
public import EFL13.LongLines
@[expose] public section

namespace SixRepair
open Finset Six
open SixCycle (IsCycleType relabel)
abbrev Outside := SixCycle.Vert


private theorem pairBudget {X : Line} {F : Fam} (g : Good X F) (seven : X.card = 7) :
    ∑ L ∈ F, (width X L).choose 2 ≤ 21 := by
  let pairs (L : Line) := (L ∩ X).powersetCard 2
  have apart : (F : Set Line).PairwiseDisjoint pairs := by
    intro L hL M hM ne
    apply disjoint_left.mpr
    intro E hE hE'
    obtain ⟨ls,sz⟩ := mem_powersetCard.mp hE
    have ms := (mem_powersetCard.mp hE').1
    obtain ⟨x,hx,y,hy,diff⟩ := one_lt_card.mp (show 1 < E.card by omega)
    exact ne (g.pair _ hL _ hM _ (mem_inter.mp (ls hx)).1 _ (mem_inter.mp (ls hy)).1
      (mem_inter.mp (ms hx)).1 (mem_inter.mp (ms hy)).1 diff)
  have sub : F.biUnion pairs ⊆ X.powersetCard 2 := by
    intro E hE
    obtain ⟨L,_,hL⟩ := mem_biUnion.mp hE
    obtain ⟨ls,sz⟩ := mem_powersetCard.mp hL
    exact mem_powersetCard.mpr ⟨fun _ h => (mem_inter.mp (ls h)).2, sz⟩
  have h := card_le_card sub
  rw [card_biUnion apart] at h
  simpa [pairs,width,card_powersetCard,seven,show Nat.choose 7 2 = 21 by decide] using h

/-- Thirty-five non-anchor lines allow outside weight fourteen. At equality each
anchored non-anchor line uses one or two outside points. -/
theorem charge36 {X : Line} {F : Fam} (g : Good X F) (seven : X.card = 7) (num : F.card ≤ 35)
    (cover : ∀ a ∉ X, ∀ x ∈ X, ∃ L ∈ F, a ∈ L ∧ x ∈ L) :
    (∑ L ∈ ordinary X F, weight L) ≤ 14 ∧
      ((∑ L ∈ ordinary X F, weight L) = 14 →
        ∀ L ∈ F, ¬ L ⊆ X → width X L ≤ 2) := by
  classical
  let crossPairs (L : Line) := (L \ X) ×ˢ (L ∩ X)
  have sub : (univ \ X) ×ˢ X ⊆ F.biUnion crossPairs := by
    rintro ⟨a,x⟩ h
    obtain ⟨ha,hx⟩ := mem_product.mp h
    obtain ⟨L,hl,u,v⟩ := cover _ (mem_sdiff.mp ha).2 _ hx
    exact mem_biUnion.mpr ⟨L,hl,mem_product.mpr
      ⟨mem_sdiff.mpr ⟨u,(mem_sdiff.mp ha).2⟩,mem_inter.mpr ⟨v,hx⟩⟩⟩
  have room : 42 ≤ ∑ L ∈ F, (crossPairs L).card := by
    have h := (card_le_card sub).trans card_biUnion_le
    simpa [card_product,card_sdiff_of_subset (subset_univ X),P,seven] using h
  let pay (L : Line) := (crossPairs L).card + (if L ⊆ X then weight L else 0)
  let slots (L : Line) := 1 + (width X L).choose 2
  have anchored (L) (hl : L ∈ F) (h : ¬ L ⊆ X) : pay L ≤ width X L := by
    have t := Nat.mul_le_mul_right (width X L) (g.inside _ hl)
    simpa [pay,crossPairs,card_product,h,width] using t
  have each (L) (hl : L ∈ F) : pay L ≤ slots L := by
    by_cases h : L ⊆ X
    · simp [pay,slots,crossPairs,h,sdiff_eq_empty_iff_subset.mpr h,inter_eq_left.mpr h,width,weight]
    · have w : width X L ≤ 7 := (card_le_card inter_subset_right).trans seven.le
      have cost : ∀ k : Fin 8, k.val ≤ 1 + k.val.choose 2 := by decide +kernel
      exact (anchored L hl h).trans (cost ⟨width X L,by omega⟩)
  have paid : ∑ L ∈ F, pay L = (∑ L ∈ F, (crossPairs L).card) +
      (∑ L ∈ ordinary X F, weight L) := by
    simp [pay,sum_add_distrib,ordinary,← sum_filter]
  have available : ∑ L ∈ F, slots L = F.card + ∑ L ∈ F, (width X L).choose 2 := by
    simp [slots,sum_add_distrib]
  have total := sum_le_sum each
  rw [paid,available] at total
  have b := pairBudget g seven
  refine ⟨by omega,?_⟩
  intro full L hL outer
  by_contra! big
  have w : width X L ≤ 7 := (card_le_card inter_subset_right).trans seven.le
  have costly : ∀ k : Fin 8, 3 ≤ k.val → k.val < 1 + k.val.choose 2 := by decide +kernel
  have lower : 3 ≤ width X L := by omega
  have strict : pay L < slots L :=
    (anchored L hL outer).trans_lt (costly ⟨width X L,by omega⟩ lower)
  have small := sum_lt_sum each ⟨L,hL,strict⟩
  rw [paid,available] at small
  omega

/-- With minimum outside degree two, the weight bound forces every local inequality to be tight. -/
theorem saturated {X : Line} {S : Fam} (seven : X.card = 7)
    (inside : ∀ L ∈ S, L ⊆ X) (size : ∀ L ∈ S, 2 ≤ L.card)
    (budget : ∑ L ∈ S, weight L ≤ 14) (minDegree : ∀ x ∈ X, 2 ≤ (star S x).card) :
    (∑ L ∈ S, weight L) = 14 ∧ (∀ L ∈ S, L.card = 2) ∧ (∀ x ∈ X, (star S x).card = 2) := by
  have inc : ∑ x ∈ X, (star S x).card = ∑ L ∈ S, L.card :=
    SixCycle.incidence X S inside
  have deg : 14 ≤ ∑ x ∈ X, (star S x).card := by
    simpa [seven] using sum_le_sum minDegree
  have each (L) (hl : L ∈ S) : L.card ≤ weight L := by
    have w := (card_le_card (inside _ hl)).trans seven.le
    have arith : ∀ k : Fin 8, 2 ≤ k.val → k.val ≤ 1 + k.val.choose 2 := by decide +kernel
    exact arith ⟨L.card,by omega⟩ (size L hl)
  have bound := sum_le_sum each
  refine ⟨by omega,?_,?_⟩
  · intro L hl
    have sizeL := size L hl
    by_contra h
    have w := (card_le_card (inside _ hl)).trans seven.le
    have arith : ∀ k : Fin 8, 3 ≤ k.val → k.val < 1 + k.val.choose 2 := by decide +kernel
    have lower : 3 ≤ L.card := by omega
    have costly : L.card < weight L := arith ⟨L.card,by omega⟩ lower
    have strict := sum_lt_sum each ⟨L,hl,costly⟩
    omega
  · intro x hx
    have lower := minDegree x hx
    by_contra h
    have costly : 2 < (star S x).card := by omega
    have strict := sum_lt_sum minDegree ⟨x,hx,costly⟩
    simp [seven] at strict
    omega

/-- Read the certified seven-point graph classification back on the actual exterior points. -/
theorem classify_outside {X : Line} {S : Fam} (seven : X.card = 7)
    (inside : ∀ L ∈ S, L ⊆ X) (size : ∀ L ∈ S, L.card = 2)
    (degree : ∀ x ∈ X, (star S x).card = 2) : IsCycleType S := by
  let e : ↥X ≃ Outside := Fintype.equivFinOfCardEq ((Fintype.card_coe X).trans seven)
  let tag (x : P) : Outside := if hx : x ∈ X then e ⟨x,hx⟩ else 0
  let untag (v : Outside) : P := (e.symm v).val
  have inv (x) (hx : x ∈ X) : untag (tag x) = x := by simp [untag,tag,hx]
  have inj : Set.InjOn tag (X : Set P) := by
    intro x hx y hy same
    exact (inv x hx).symm.trans ((congrArg untag same).trans (inv y hy))
  let G := relabel tag S
  have reg : SixCycle.Regular G := by
    intro v
    let x := untag v
    have hx : x ∈ X := (e.symm v).property
    have same : tag x = v := by simp [tag,hx,x,untag]
    rw [← same,SixCycle.star_relabel inj inside hx,
      SixCycle.card_relabel (G := SixCycle.star S x) inj (fun L hL => inside L (mem_filter.mp hL).1)]
    exact degree x hx
  have pair : SixCycle.PairOnly G := by
    intro L hl
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hl
    have eq := card_image_of_injOn (s := E) (inj.mono (inside E hE))
    exact eq.trans (size E hE)
  have undo := SixCycle.relabel_inverse tag untag inside inv
  have untagInj : Function.Injective untag := Subtype.val_injective.comp e.symm.injective
  have typ := SixCycle.isCycleType_relabel untagInj (SixCycle.classify G reg pair)
  rwa [show relabel untag G = S from undo] at typ

/-- A matching reservation cannot leave an unused point in a two-regular exterior graph. -/
theorem obstructs_caps {X : Line} {S Z : Fam} (seven : X.card = 7)
    (degree : ∀ x ∈ X, (star S x).card = 2) (sub : Z ⊆ S) (apart : Apart Z) :
    ¬ Caps X (S \ Z) := by
  intro lim
  have every (x) (hx : x ∈ X) : 1 ≤ (star (S \ Z) x).card := by
    have one : (star Z x).card ≤ 1 := card_le_one.mpr fun L hL M hM =>
      apart L (mem_filter.mp hL).1 M (mem_filter.mp hM).1 x (mem_filter.mp hL).2 (mem_filter.mp hM).2
    have starSub : star Z x ⊆ star S x := filter_subset_filter _ sub
    have eq : star (S \ Z) x = star S x \ star Z x := by
      ext L
      simp only [Six.star,mem_sdiff,mem_filter]
      tauto
    rw [eq]
    have split := card_sdiff_add_card_eq_card starSub
    have deg := degree x hx
    omega
  have h : X ⊆ high X (S \ Z) 1 := fun x hx => mem_filter.mpr ⟨hx,every x hx⟩
  have le := card_le_card h
  have impossible := lim.one
  omega

/-- The full geometry at exactly 36 lines, projected away from a six-point line. -/
theorem exact36_split (F : Fam) (A : Line) (member : A ∈ F) (anchor : A.card = 6)
    (number : F.card = 36) (length : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (complete : ∀ x y : P, x ≠ y → ∃ L ∈ F, x ∈ L ∧ y ∈ L) :
    let X := univ \ A
    let R := F.erase A
    let S := ordinary X R
    X.card = 7 ∧ Good X R ∧ (∑ L ∈ S, weight L) ≤ 14 ∧
      ((∃ x ∈ X, (star S x).card ≤ 1) ∨
        (∑ L ∈ S, weight L) = 14 ∧ (∀ L ∈ S, L.card = 2) ∧
          IsCycleType S ∧ (∀ L ∈ R, ¬ L ⊆ X → width X L ≤ 2) ∧
          ∀ Z ⊆ S, Apart Z → ¬ Caps X (S \ Z)) := by
  let X := univ \ A
  let R := F.erase A
  let S := ordinary X R
  have seven : X.card = 7 := by simp [X,card_sdiff_of_subset (subset_univ A),P,anchor]
  have g : Good X R := by
    refine ⟨?_,?_,fun L hl => length L (mem_erase.mp hl).2⟩
    · intro L hl M hm x xl y yl xm ym ne
      by_contra diff
      exact ne (card_le_one.mp (linear L (mem_erase.mp hl).2 M (mem_erase.mp hm).2 diff)
        x (mem_inter.mpr ⟨xl,xm⟩) y (mem_inter.mpr ⟨yl,ym⟩))
    · intro L hl
      have eq : L \ X = L ∩ A := by ext p; simp [X]
      rw [eq]
      exact linear _ (mem_erase.mp hl).2 _ member (mem_erase.mp hl).1
  have num : R.card ≤ 35 := by rw [card_erase_of_mem member,number]
  have cross : ∀ a ∉ X, ∀ x ∈ X, ∃ L ∈ R, a ∈ L ∧ x ∈ L := by
    intro a ha x hx
    have inA : a ∈ A := by simpa [X] using ha
    have outA := (mem_sdiff.mp hx).2
    obtain ⟨L,hL,al,xl⟩ := complete a x (fun eq => outA (eq ▸ inA))
    exact ⟨L,mem_erase.mpr ⟨fun eq => outA (eq ▸ xl),hL⟩,al,xl⟩
  obtain ⟨bound,slack⟩ := charge36 g seven num cross
  refine ⟨seven,g,bound,?_⟩
  by_cases sparse : ∃ x ∈ X, (star S x).card ≤ 1
  · exact Or.inl sparse
  have minDegree : ∀ x ∈ X, 2 ≤ (star S x).card := by
    intro x hx
    by_contra! low
    exact sparse ⟨x,hx,by omega⟩
  have inside (L) (h : L ∈ S) : L ⊆ X := (mem_filter.mp h).2
  obtain ⟨full,pair,degree⟩ := saturated seven inside (fun L h => g.length L (mem_filter.mp h).1)
    bound minDegree
  exact Or.inr ⟨full,pair,classify_outside seven inside pair degree,slack full,
    fun Z hZ apart => obstructs_caps seven degree hZ apart⟩

#check @exact36_split
end SixRepair

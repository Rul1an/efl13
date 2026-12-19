module
public import EFL13.FiveReserveData
@[expose] public section

namespace SixCaps
open Finset Six
open SixCycle (relabel)

theorem five_avoid {X : Line} {S : Fam} (five : FiveCase X S) (v : P) :
    ∃ B ∈ S, ∃ C ∈ S, Disjoint B C ∧ v ∉ B ∧ v ∉ C := by
  obtain ⟨Y,_,fiveY,fiveS,supports,degree⟩ := five
  let e := Labeling.ofCard Y 5 fiveY (by decide)
  let G := relabel e.tag S
  have inside (L) (hL : L ∈ S) : L ⊆ Y := (supports L hL).1
  have pair (L) (hL : L ∈ G) : L.card = 2 := by
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hL
    exact (card_image_of_injOn (e.injOn.mono (inside E hE))).trans (supports E hE).2
  have sz : G.card = 5 :=
    (SixCycle.card_relabel e.injOn inside).trans fiveS
  have regular (p : Fin 5) : (SixCycle.star G p).card = 2 := by
    rw [← e.right p,SixCycle.star_relabel e.injOn inside (e.inside p),
      SixCycle.card_relabel (G := SixCycle.star S (e.point p)) e.injOn
        (fun E hE => inside E (mem_filter.mp hE).1)]
    exact degree _ (e.inside p)
  have short : G ⊆ (univ : Finset (Fin 5)).powersetCard 2 :=
    fun L hL => mem_powersetCard.mpr ⟨subset_univ _,pair L hL⟩
  have accepted : G ∈ Five.accepted :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨short,sz⟩,regular⟩
  obtain ⟨E,hE,F,hF,dis,hv,hv'⟩ := Five.matching_away G accepted (e.tag v)
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hE
  obtain ⟨C,hC,rfl⟩ := mem_image.mp hF
  exact ⟨B,hB,C,hC,disjoint_left.mpr (fun x hx hy =>
    disjoint_left.mp dis (mem_image.mpr ⟨x,hx,rfl⟩) (mem_image.mpr ⟨x,hy,rfl⟩)),
    fun h => hv (mem_image.mpr ⟨v,h,rfl⟩),fun h => hv' (mem_image.mpr ⟨v,h,rfl⟩)⟩

theorem five_degree_le {X : Line} {S : Fam} (five : FiveCase X S) (v : P) :
    (star S v).card ≤ 2 := by
  obtain ⟨Y,_,_,_,inside,degree⟩ := five
  by_cases h : v ∈ Y
  · exact (degree v h).le
  · have eq : star S v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro L hL
      exact h ((inside L (mem_filter.mp hL).1).1 (mem_filter.mp hL).2)
    simp [eq]

theorem five_spend {X : Line} {S : Fam} (five : FiveCase X S) : spend S = 10 := by
  obtain ⟨Y,_,_,sz,inside,_⟩ := five
  rw [spend_pairs (fun L hL => (inside L hL).2),sz]

/-- Seven pair lines on a six-point support cannot all intersect. -/
theorem disjoint_on_six {X : Line} {S : Fam} (six : X.card = 6) (seven : S.card = 7)
    (inside : ∀ L ∈ S, L ⊆ X) (pairs : ∀ L ∈ S, L.card = 2) :
    ∃ B ∈ S, ∃ C ∈ S, Disjoint B C := by
  let e := Labeling.ofCard X 6 six (by decide)
  let G := relabel e.tag S
  have pair (L) (hl : L ∈ G) : L.card = 2 := by
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hl
    exact (card_image_of_injOn (e.injOn.mono (inside E hE))).trans (pairs E hE)
  have sz : G.card = 7 := (SixCycle.card_relabel e.injOn inside).trans seven
  have linear : EFLFisher.Linear G := by
    intro L hL M hM ne
    by_contra! h
    have low : 2 ≤ (L ∩ M).card := by omega
    have leL : L.card ≤ (L ∩ M).card := (pair L hL).le.trans low
    have leM : M.card ≤ (L ∩ M).card := (pair M hM).le.trans low
    exact ne ((eq_of_subset_of_card_le inter_subset_left leL).symm.trans
      (eq_of_subset_of_card_le inter_subset_right leM))
  obtain ⟨B,hB,C,hC,_,dis⟩ := EFLFisher.disjoint_pair G (fun L hL => (pair L hL).ge)
    linear (by omega)
  obtain ⟨E,hE,rfl⟩ := mem_image.mp hB
  obtain ⟨F,hF,rfl⟩ := mem_image.mp hC
  exact ⟨E,hE,F,hF,disjoint_left.mpr (fun x hx hy =>
    disjoint_left.mp dis (mem_image.mpr ⟨x,hx,rfl⟩) (mem_image.mpr ⟨x,hy,rfl⟩))⟩

end SixCaps

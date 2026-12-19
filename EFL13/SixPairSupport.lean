module
public import EFL13.EvenPairDegrees
public import EFL13.M27.Pairs
@[expose] public section

namespace EFLOddLines
open EFL13Geometry EFLThreeFivesM25 Finset

def evenSupport (Q : Family) : Line := (Q.filter (fun L => L.card ≠ 2 ∧ L.card % 2 = 0)).biUnion id

/-- All six leaves of a six-star lie on even nonpair lines. -/
theorem lift_small_even_support (Q : Family) (g : EFLLeeg15.Lineair Q)
    (few : count Q 2 ≤ 6) (small : (evenSupport Q).card ≤ 5)
    (col : EFLCritical.Colorable (Q.filter (3 ≤ ·.card)) 13) : EFL13Completion.Colorable Q := by
  rcases EFLM27Structural.lift_over_six_pairs_or_star Q g few col with done | ⟨x,degree,star⟩
  · exact done
  let G := EFLM27Structural.pairs Q
  have gp : PairGraph G := fun _ h => (mem_filter.mp h).2
  have incl : around G x ⊆ evenSupport Q := by
    intro y hy
    obtain ⟨ne,edge⟩ := (mem_filter.mp hy).2
    have eQ := (mem_filter.mp edge).1
    have leaf : incident G y = {{x,y}} := by
      ext M
      constructor
      · intro hm
        obtain ⟨mg,ym⟩ := mem_filter.mp hm
        have mx : M ∈ incident G x := star.symm ▸ mg
        have eq := EFLLeeg15.uniekL g (mem_filter.mp mg).1 eQ ne.symm
          (mem_filter.mp mx).2 ym (by simp) (by simp)
        exact mem_singleton.mpr eq
      · rintro hm
        obtain rfl := mem_singleton.mp hm
        exact mem_filter.mpr ⟨edge,by simp⟩
    by_contra outside
    have par := even_degree_at g y (by
      intro L hl yl nt
      by_contra fail
      exact outside (mem_biUnion.mpr ⟨L,mem_filter.mpr ⟨hl,nt,by omega⟩,yl⟩))
    change (incident G y).card % 2 = 0 at par
    rw [leaf,card_singleton] at par
    omega
  have n := card_le_card incl
  rw [card_around gp] at n
  change deg G x = 6 at degree
  omega

theorem six_pairs_rank_three (Q : Family) (g : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (few : count Q 2 ≤ 6) : EFL13Completion.Colorable Q := by
  apply EFLM27Structural.lift_over_six_pairs Q g few
  · intro x
    have b := six_no_star g (fun L h nt => by have := cap L h; have := g.size L h; omega) few x
    omega
  · exact EFLM26OneQuad.all_triples_colorable _ (fun L hl M hm ne =>
      g.linear L (mem_filter.mp hl).1 M (mem_filter.mp hm).1 ne)
      (fun L hl => le_antisymm (cap L (mem_filter.mp hl).1) (mem_filter.mp hl).2)

end EFLOddLines

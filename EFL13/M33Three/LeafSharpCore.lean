module
public import EFL13.M33Three.LeafSharpCount
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}
structure Dense (Q S : Family) : Prop where
  lin : Linear Q
  top : ∀ x, degree Q x ≤ 4
  sep : apart Q
  sub : S ⊆ tri Q
  big : ∀ T ∈ S, 6 ≤ (nbrs S T).card

theorem Dense.le (g : Dense Q S) (x : P) : d S x ≤ degree Q x :=
  card_le_card (filter_subset_filter _ g.sub)

theorem Dense.bound (g : Dense Q S) (m : U ∈ S) (inU : p ∈ U) :
    ∃ x ∈ U, ∃ y ∈ U, x ≠ p ∧ y ≠ p ∧ x ≠ y ∧ 9 ≤ d S p + d S x + d S y := by
  have two : (U.erase p).card = 2 := by rw [card_erase_of_mem inU,(mem_filter.mp (g.sub m)).2]
  obtain ⟨x,y,ne,e⟩ := card_eq_two.mp two
  have hx : x ∈ U.erase p := by simp [e]
  have hy : y ∈ U.erase p := by simp [e]
  obtain ⟨xp,hx⟩ := mem_erase.mp hx
  obtain ⟨yp,hy⟩ := mem_erase.mp hy
  refine ⟨x,hx,y,hy,xp,yp,ne,?_⟩
  let f := fun z => (atPt S z).erase U
  have within : nbrs S U ⊆ U.biUnion f := by
    intro L ht
    obtain ⟨sl,diff,z,hz⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨z,(mem_inter.mp hz).1,
      mem_erase.mpr ⟨diff,mem_filter.mpr ⟨sl,(mem_inter.mp hz).2⟩⟩⟩
  have eq (z) (hz : z ∈ U) : (f z).card + 1 = d S z := by
    have a : U ∈ atPt S z := mem_filter.mpr ⟨m,hz⟩
    exact card_erase_add_one a
  have n := (g.big U m).trans ((card_le_card within).trans card_biUnion_le)
  rw [← add_sum_erase _ _ inU,e,sum_pair ne] at n
  have := eq p inU
  have := eq x hx
  have := eq y hy
  omega

theorem Dense.lowLink (g : Dense Q S) (m : U ∈ S) (inU : p ∈ U) (low : d S p ≤ 2) :
    d S p = 2 ∧ ∃ x ∈ U, x ≠ p ∧ d S x = 4 := by
  obtain ⟨x,hx,y,hy,xp,yp,ne,h⟩ := g.bound m inU
  have damp := g.sep U (g.sub m) x hx
  have := g.le x
  have := g.le y
  have := g.top x
  have := g.top y
  have one : degree Q x = 4 → degree Q y ≤ 3 := fun e => damp e y hy ne.symm
  refine ⟨by omega,?_⟩
  by_cases a : d S x = 4
  · exact ⟨x,hx,xp,a⟩
  exact ⟨y,hy,yp,by omega⟩
end Sharp
end EFL13M33Three.Outside.Regular.Leaf

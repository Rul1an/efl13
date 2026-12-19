module
public import EFL13.M33Three.LeafSharpAssign
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}

theorem stock (one : degree Q p = 1) (low : ∀ x, x ≠ p → 2 ≤ degree Q x)
    (top : ∀ x, degree Q x ≤ 4) (sep : apart Q) (t : count Q 3 = 11)
    (u : U ∈ tri Q) (pu : p ∈ U) : Supply Q Uᶜ := by
  have n := (mem_filter.mp u).2
  have hi := mass8 one low top t
  have bound := twoMax sep t
  have size : Uᶜ.card = 10 := by rw [card_compl,Fintype.card_fin,n]
  have range (x) (hx : x ∈ Uᶜ) : 2 ≤ degree Q x ∧ degree Q x ≤ 4 :=
    ⟨low x (fun e => mem_compl.mp hx (e.symm ▸ pu)),top x⟩
  refine ⟨size,range,?_,?_,?_⟩
  · have sub : Uᶜ \ (high Q ∪ centres Q) ⊆ group Q Uᶜ 2 := by
      intro x hx
      obtain ⟨m,out⟩ := mem_sdiff.mp hx
      have := range x m
      simp only [high,centres,mem_union,mem_filter,mem_univ,true_and,not_or] at out
      exact mem_filter.mpr ⟨m,by omega⟩
    have := (le_trans (le_card_sdiff _ _) (card_le_card sub))
    have := card_union_le (high Q) (centres Q)
    omega
  · have sub : high Q \ U.erase p ⊆ group Q Uᶜ 3 := by
      intro x hx
      obtain ⟨m,out⟩ := mem_sdiff.mp hx
      have dx := (mem_filter.mp m).2
      have ne : x ≠ p := by grind
      exact mem_filter.mpr ⟨mem_compl.mpr (fun xU => out (mem_erase.mpr ⟨ne,xU⟩)),dx⟩
    have := le_trans (le_card_sdiff _ _) (card_le_card sub)
    rw [card_erase_of_mem pu] at this
    omega
  by_cases big : (group Q Uᶜ 4).Nonempty
  · exact .inl big
  have sub : centres Q ⊆ U := by
    intro x hx
    by_contra miss
    exact big ⟨x,mem_filter.mpr ⟨mem_compl.mpr miss,(mem_filter.mp hx).2⟩⟩
  have lim : (centres Q).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    have := sep U u x (sub hx) (mem_filter.mp hx).2 y (sub hy) (Ne.symm ne)
    have := (mem_filter.mp hy).2
    omega
  exact Or.inr (by omega)

theorem stockEdges (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (one : degree Q p = 1) (u : U ∈ tri Q) (pu : p ∈ U) (sub : L ⊆ Uᶜ) :
    spokes p L ⊆ pairs Q := by
  intro T ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  have miss := mem_compl.mp (sub hx)
  have ne : p ≠ x := by grind
  refine mem_filter.mpr ⟨(forced_pair lin cov ne).mpr ?_,by simp [ne]⟩
  rintro ⟨V,hV,pV,xV,ge⟩
  have m : V ∈ atPt (tri Q) p :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hV,le_antisymm (cap _ hV) ge⟩,pV⟩
  have eq : V = U := card_le_one.mp one.le V m U (mem_filter.mpr ⟨u,pu⟩)
  exact miss (eq ▸ xV)

end Sharp
end EFL13M33Three.Outside.Regular.Leaf

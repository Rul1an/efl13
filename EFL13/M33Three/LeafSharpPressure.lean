module
public import EFL13.M33Three.LeafSharpCore
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}
theorem Dense.four (g : Dense Q S) (h : d S p = 4) : degree Q p = 4 :=
  le_antisymm (g.top p) (h ▸ g.le p)

theorem Dense.fan (g : Dense Q S) (h : d S p = 4) : 4 ≤ (high Q).card := by
  have pick (T) (ht : T ∈ atPt S p) : ∃ x ∈ T, degree Q x = 3 := by
    obtain ⟨m,pt⟩ := mem_filter.mp ht
    obtain ⟨x,hx,y,hy,xp,yp,_,n⟩ := g.bound m pt
    have damp := g.sep T (g.sub m) p pt (g.four h)
    have := damp x hx xp
    have := damp y hy yp
    have := g.le x
    have := g.le y
    by_cases a : degree Q x = 3
    · exact ⟨x,hx,a⟩
    exact ⟨y,hy,by omega⟩
  choose! f hit val using pick
  have inj : Set.InjOn f (atPt S p) := by
    intro T ht V hv e
    have ne : p ≠ f T := by
      intro q
      have n := val T ht
      rw [← q,g.four h] at n
      omega
    obtain ⟨a,b⟩ := mem_filter.mp ht
    obtain ⟨u,v⟩ := mem_filter.mp hv
    exact Five.same g.lin (mem_filter.mp (g.sub a)).1 (mem_filter.mp (g.sub u)).1 ne b
      (hit T ht) v (by rw [e]; exact hit V hv)
  have incl : (atPt S p).image f ⊆ high Q := by
    intro x hx
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,val T ht⟩
  have le := card_le_card incl
  rw [card_image_iff.mpr inj] at le
  exact h ▸ (show d S p ≤ (high Q).card from le)

theorem Dense.noSmall (g : Dense Q S) (budget : (high Q).card + 2 * (centres Q).card ≤ 7)
    (m : U ∈ S) (inU : p ∈ U) : 3 ≤ d S p := by
  by_contra! h
  obtain ⟨two,x,hx,xp,h4⟩ := g.lowLink m inU (by omega)
  have many := g.fan h4
  have one : (centres Q).card ≤ 1 := by omega
  have extra : 1 < (atPt S p).card := by change 1 < d S p; omega
  obtain ⟨V,hv,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({U} : Family).card < (atPt S p).card by simpa using extra)
  obtain ⟨r,j⟩ := mem_filter.mp hv
  obtain ⟨_,y,hy,_,y4⟩ := g.lowLink r j two.le
  have eq : x = y := card_le_one.mp one x
    (mem_filter.mpr ⟨mem_univ _,g.four h4⟩) y (mem_filter.mpr ⟨mem_univ _,g.four y4⟩)
  subst y
  have eq := Five.same g.lin (mem_filter.mp (g.sub r)).1 (mem_filter.mp (g.sub m)).1 xp hy j hx inU
  exact out (mem_singleton.mpr eq)
end Sharp
end EFL13M33Three.Outside.Regular.Leaf

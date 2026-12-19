module
public import EFL13.M33Three.LeafSharpCut
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}
theorem Dense.rigid (g : Dense Q S) (h : d S p = 4) (four : (high Q).card ≤ 4) :
    ∀ x ∈ high Q, d S x = 3 := by
  have pick (T) (ht : T ∈ atPt S p) : ∃ x ∈ T, degree Q x = 3 ∧ d S x = 3 := by
    obtain ⟨m,pt⟩ := mem_filter.mp ht
    obtain ⟨x,hx,y,hy,xp,yp,_,n⟩ := g.bound m pt
    have damp := g.sep T (g.sub m) p pt (g.four h)
    have := damp x hx xp
    have := damp y hy yp
    have := g.le x
    have := g.le y
    by_cases a : d S x = 3
    · exact ⟨x,hx,by omega,a⟩
    exact ⟨y,hy,by omega,by omega⟩
  choose! f hit val using pick
  have inj : Set.InjOn f (atPt S p) := by
    intro T ht V hv e
    have ne : p ≠ f T := by
      intro q
      have n := (val T ht).1
      rw [← q,g.four h] at n
      omega
    obtain ⟨a,b⟩ := mem_filter.mp ht
    obtain ⟨u,v⟩ := mem_filter.mp hv
    exact Five.same g.lin (mem_filter.mp (g.sub a)).1 (mem_filter.mp (g.sub u)).1 ne b
      (hit T ht) v (by rw [e]; exact hit V hv)
  have incl : (atPt S p).image f ⊆ high Q := by
    intro x hx
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(val T ht).1⟩
  have eq := eq_of_subset_of_card_le incl (by
    rw [card_image_iff.mpr inj]
    exact four.trans h.ge)
  intro x hx
  rw [← eq] at hx
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hx
  exact (val T ht).2

theorem Dense.inner (g : Dense Q S) (four : (centres Q).card ≤ 2)
    (x : P) (hx : x ∈ high Q) (dx : d S x = 3) : ∃ T ∈ S, x ∈ T ∧ T ⊆ high Q := by
  have someT : ∃ T ∈ atPt S x, ∀ y ∈ T, degree Q y ≤ 3 := by
    by_contra! no
    choose! f hit val using no
    have inj : Set.InjOn f (atPt S x) := by
      intro T ht V hv e
      have ne : x ≠ f T := by
        intro a
        have n := val T ht
        rw [← a,(mem_filter.mp hx).2] at n
        omega
      obtain ⟨a,b⟩ := mem_filter.mp ht
      obtain ⟨u,v⟩ := mem_filter.mp hv
      exact Five.same g.lin (mem_filter.mp (g.sub a)).1 (mem_filter.mp (g.sub u)).1 ne b
        (hit T ht) v (by rw [e]; exact hit V hv)
    have incl : (atPt S x).image f ⊆ centres Q := by
      intro y hy
      obtain ⟨T,ht,rfl⟩ := mem_image.mp hy
      have := val T ht
      have := g.top (f T)
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    have le := (card_le_card incl).trans four
    rw [card_image_iff.mpr inj] at le
    change d S x ≤ 2 at le
    omega
  obtain ⟨T,m,r⟩ := someT
  obtain ⟨n,k⟩ := mem_filter.mp m
  refine ⟨T,n,k,?_⟩
  intro i hi
  have le := r i hi
  have big : 3 ≤ d S i := by
    by_contra! low
    obtain ⟨_,j,hj,_,j4⟩ := g.lowLink n hi (by omega)
    have := r j hj
    have := g.le j
    omega
  exact mem_filter.mpr ⟨mem_univ _,le_antisymm le (big.trans (g.le i))⟩

theorem Dense.smallHigh (g : Dense Q S) (four : (centres Q).card ≤ 2)
    (size : (high Q).card = 4) (top : d S p = 4) : False := by
  have inner (x) (hx : x ∈ high Q) := g.inner four x hx (g.rigid top size.le x hx)
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (high Q).card)
  obtain ⟨T,m,_,s⟩ := inner x hx
  have k := (mem_filter.mp (g.sub m)).2
  obtain ⟨y,hy,out⟩ := exists_mem_notMem_of_card_lt_card (show T.card < (high Q).card by omega)
  obtain ⟨V,n,hit,sub⟩ := inner y hy
  have l := (mem_filter.mp (g.sub n)).2
  have ne : T ≠ V := by rintro rfl; exact out hit
  have := g.lin T (mem_filter.mp (g.sub m)).1 V (mem_filter.mp (g.sub n)).1 ne
  have := card_union_add_card_inter T V
  have := card_le_card (union_subset s sub)
  omega
end Sharp
end EFL13M33Three.Outside.Regular.Leaf

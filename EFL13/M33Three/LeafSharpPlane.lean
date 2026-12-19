module
public import EFL13.M33Three.LeafSharpEight
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}
theorem Dense.noSmall8 (g : Dense Q S) (budget : (high Q).card + 2 * (centres Q).card ≤ 8)
    (m : U ∈ S) (inU : p ∈ U) : 3 ≤ d S p := by
  by_contra! h
  obtain ⟨two,x,hx,xp,h4⟩ := g.lowLink m inU (by omega)
  have many := g.fan h4
  have one : (centres Q).card ≤ 1 := by
    by_contra! h
    exact g.smallHigh (p:=x) (by omega) (by omega) h4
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

def Plane (Q : Family) (F : Line) :=
  F.card = 7 ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y →
    ∃ T ∈ tri Q, T ⊆ F ∧ x ∈ T ∧ y ∈ T

theorem Dense.plane (g : Dense Q S) (budget : (high Q).card + 2 * (centres Q).card ≤ 8)
    (pos : 0 < (centres Q).card) (non : S.Nonempty) :
    (centres Q).card = 1 ∧ Plane Q (high Q ∪ centres Q) := by
  let F := high Q ∪ centres Q
  have bound : F.card ≤ 7 := (card_union_le _ _).trans (by omega)
  have linS : Linear S := by
    intro U u V v
    exact g.lin U (mem_filter.mp (g.sub u)).1 V (mem_filter.mp (g.sub v)).1
  have eq : tri S = S := filter_true_of_mem (fun U u => (mem_filter.mp (g.sub u)).2)
  have sub (T) (h : T ∈ S) : T ⊆ F := by
    intro i hi
    have := (g.noSmall8 budget h hi).trans (g.le i)
    have := g.top i
    simp only [F,high,centres,mem_union,mem_filter,mem_univ,true_and]
    omega
  have all (x) (T) (h : T ∈ S) (hit : x ∈ T) : support S x = F ∧ F.card = 7 := by
    have low : 3 ≤ degree S x := by unfold degree; rw [eq]; exact g.noSmall8 budget h hit
    have size := support_size linS x (by omega)
    have inc : support S x ⊆ F := by
      intro i hi
      obtain ⟨U,u,m⟩ := mem_biUnion.mp hi
      have j := (mem_filter.mp u).1
      change U ∈ tri S at j
      rw [eq] at j
      exact sub U j m
    have := card_le_card inc
    exact ⟨eq_of_subset_of_card_le inc (by omega),by omega⟩
  obtain ⟨T,ht⟩ := non
  have n := (mem_filter.mp (g.sub ht)).2
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨sa,sz⟩ := all a T ht ha
  have le : F.card ≤ (high Q).card + (centres Q).card := card_union_le _ _
  have through (x y) (e : support S x = F) (hy : y ∈ F) :
      ∃ U ∈ S, x ∈ U ∧ y ∈ U := by
    rw [← e] at hy
    obtain ⟨U,u,m⟩ := mem_biUnion.mp hy
    obtain ⟨j,k⟩ := mem_filter.mp u
    change U ∈ tri S at j
    rw [eq] at j
    exact ⟨U,j,k,m⟩
  refine ⟨by omega,sz,?_⟩
  intro x hx y hy _
  obtain ⟨U,h,_,i⟩ := through a x sa hx
  obtain ⟨V,l,j,k⟩ := through x y (all x U h i).1 hy
  exact ⟨V,g.sub l,sub V l,j,k⟩

theorem planeOrSix (lin : Linear Q) (top : ∀ x, degree Q x ≤ 4) (sep : apart Q)
    (budget : (high Q).card + 2 * (centres Q).card ≤ 8) (pos : 0 < (centres Q).card) :
    Six (tri Q) ∨ (centres Q).card = 1 ∧ Plane Q (high Q ∪ centres Q) := by
  by_cases peel : Degenerate 5 (tri Q)
  · exact .inl (colour_of_degenerate peel)
  unfold Degenerate at peel
  push Not at peel
  obtain ⟨S,sub,non,big⟩ := peel
  have g : Dense Q S := ⟨lin,top,sep,sub,big⟩
  exact .inr (g.plane budget pos non)
end Sharp
end EFL13M33Three.Outside.Regular.Leaf

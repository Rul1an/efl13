module
public import EFL13.M33Three.LeafSharpOne
public import EFL13.M33Three.LeafSharpHinge
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}
variable {F : Line}

theorem capacity (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card)
    (cap : ∀ U ∈ Q, U.card ≤ 3) (A : Family) (sub : A ⊆ Q)
    (x : P) (inF : ∀ U ∈ A, x ∈ U → U ⊆ F) (hx : x ∈ F) :
    d A x + degree A x ≤ F.card - 1 := by
  let f := fun T : Line => T.erase x
  have dis (U) (u : U ∈ atPt A x) (V) (v : V ∈ atPt A x) (ne : U ≠ V) :
      Disjoint (f U) (f V) :=
    punctured_disjoint lin x (sub (mem_filter.mp u).1) (sub (mem_filter.mp v).1)
      (mem_filter.mp u).2 (mem_filter.mp v).2 ne
  have eq (U) (u : U ∈ atPt A x) : (f U).card = 1 + if U.card = 3 then 1 else 0 := by
    obtain ⟨m,h⟩ := mem_filter.mp u
    have := sz U (sub m)
    have := cap U (sub m)
    unfold f
    rw [card_erase_of_mem h]
    split <;> omega
  have incl : (atPt A x).biUnion f ⊆ F.erase x := by
    intro y h
    obtain ⟨U,u,t⟩ := mem_biUnion.mp h
    obtain ⟨m,q⟩ := mem_filter.mp u
    exact mem_erase.mpr ⟨(mem_erase.mp t).1,inF U m q (mem_erase.mp t).2⟩
  have e : (atPt A x).filter (fun U => U.card = 3) = atPt (tri A) x := by
    ext T
    simp only [tri,atPt,mem_filter]
    tauto
  have h := card_le_card incl
  rw [card_erase_of_mem hx,card_biUnion dis,sum_congr rfl eq,sum_add_distrib,sum_const,
    smul_eq_mul,mul_one,← card_filter,e] at h
  exact h

theorem noThree (lin : Linear Q) (sub : S ⊆ tri Q) (n : S.card = 3)
    (small : F.card = 5) (inside : ∀ U ∈ S, U ⊆ F) : False := by
  obtain ⟨U,V,W,a,b,c,e⟩ := card_eq_three.mp n
  subst S
  have u := sub (show U ∈ ({U,V,W} : Family) by simp)
  have v := sub (show V ∈ ({U,V,W} : Family) by simp)
  have w := sub (show W ∈ ({U,V,W} : Family) by simp)
  obtain ⟨hu,i⟩ := mem_filter.mp u
  obtain ⟨hv,j⟩ := mem_filter.mp v
  obtain ⟨hw,k⟩ := mem_filter.mp w
  have := lin U hu V hv a
  have := lin U hu W hw b
  have := lin V hv W hw c
  have t := card_le_card (union_subset (union_subset (inside U (by simp))
    (inside V (by simp))) (inside W (by simp)))
  have d := card_union_add_card_inter (U ∪ V) W
  rw [union_inter_distrib_right] at d
  have := card_union_le (U ∩ W) (V ∩ W)
  have := card_union_add_card_inter U V
  omega
end Sharp
end EFL13M33Three.Outside.Regular.Leaf

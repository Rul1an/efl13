module
public import EFL13.M33Three.FanIndependent
@[expose] public section

namespace EFLFan
open Finset
variable {V C D : Type} [DecidableEq V] [DecidableEq C] [DecidableEq D]
  [Fintype V] [Fintype D] [Nonempty D]

/-- On each pair joining two saturated vertices, the given colouring
leaves some common colour unused. Different pairs need not use different colours.
Move a maximal matching of such pairs to the given palette. -/
theorem absorb (H F : Edges V) (c : Finset V → C) (ok : Valid H c)
    (apart : Disjoint H F) (sz : Pairs F)
    (room : ∀ x, (atPt F x).card ≤ Fintype.card D)
    (free : ∀ x y, {x,y} ∈ F → (atPt F x).card = Fintype.card D →
      (atPt F y).card = Fintype.card D → ∃ z, z ∉ used H c x ∪ used H c y) :
    ∃ f : Finset V → C ⊕ D, Valid (H ∪ F) f ∧ ∀ T ∈ H, f T = Sum.inl (c T) := by
  classical
  induction F using Finset.strongInductionOn generalizing H c with
  | _ F ih =>
    by_cases sep : ∀ x y, {x,y} ∈ F → (atPt F x).card = Fintype.card D →
        (atPt F y).card < Fintype.card D
    · obtain ⟨d,hd⟩ := independent (C:=D) F sz room sep
      let f := fun T => if T ∈ H then (Sum.inl (c T) : C ⊕ D) else Sum.inr (d T)
      refine ⟨f,?_,fun T ht => ite_eq_left ht⟩
      intro x A a B b eq
      obtain ⟨ha,ax⟩ := mem_filter.mp a
      obtain ⟨hb,bx⟩ := mem_filter.mp b
      unfold f at eq
      by_cases l : A ∈ H <;> by_cases r : B ∈ H <;> simp [l,r] at eq
      · exact ok x (mem_filter.mpr ⟨l,ax⟩) (mem_filter.mpr ⟨r,bx⟩) eq
      exact hd x (mem_filter.mpr ⟨(mem_union.mp ha).resolve_left l,ax⟩)
        (mem_filter.mpr ⟨(mem_union.mp hb).resolve_left r,bx⟩) eq
    push Not at sep
    obtain ⟨p,q,m,hp,hq⟩ := sep
    obtain ⟨z,hz⟩ := free p q m hp (le_antisymm (room q) hq)
    let L : Finset V := {p,q}
    let R := F.erase L
    let B := insert L H
    let b := fun T => if T = L then z else c T
    have old : L ∉ H := fun h => disjoint_left.mp apart h m
    have kept (T) (ht : T ∈ H) : b T = c T :=
      ite_eq_right (fun e : T = L => old (e ▸ ht))
    have miss (x) (xt : x ∈ L) (T) (ht : T ∈ H) (tx : x ∈ T) : b L ≠ b T := by
      rw [kept T ht,show b L = z from ite_eq_left rfl]
      intro he
      have u : z ∈ used H c x := mem_image.mpr ⟨T,mem_filter.mpr ⟨ht,tx⟩,he.symm⟩
      simp only [L,mem_insert,mem_singleton] at xt
      rcases xt with rfl|rfl
      · exact hz (mem_union_left _ u)
      exact hz (mem_union_right _ u)
    have good : Valid B b := by
      intro x X hx Y hy e
      obtain ⟨xx,xt⟩ := mem_filter.mp hx
      obtain ⟨yy,yt⟩ := mem_filter.mp hy
      rcases mem_insert.mp xx with xl|a <;> rcases mem_insert.mp yy with yl|d
      · exact xl.trans yl.symm
      · subst X; exact (miss x xt Y d yt e).elim
      · subst Y; exact (miss x yt X a xt e.symm).elim
      rw [kept X a,kept Y d] at e
      exact ok x (mem_filter.mpr ⟨a,xt⟩) (mem_filter.mpr ⟨d,yt⟩) e
    have sub : R ⊆ F := erase_subset _ _
    have incl (x) : atPt R x ⊆ atPt F x := filter_subset_filter _ sub
    have full (x) (h : (atPt R x).card = Fintype.card D) :
        (atPt F x).card = Fintype.card D ∧ used B b x ⊆ used H c x := by
      have same := eq_of_subset_of_card_le (incl x) ((room x).trans h.ge)
      refine ⟨same ▸ h,?_⟩
      intro i hi
      obtain ⟨T,ht,rfl⟩ := mem_image.mp hi
      obtain ⟨tb,xt⟩ := mem_filter.mp ht
      rcases mem_insert.mp tb with e|a
      · subst T
        have bad : L ∈ atPt R x := same.symm ▸ (mem_filter.mpr ⟨m,xt⟩ : L ∈ atPt F x)
        exact ((mem_erase.mp (mem_filter.mp bad).1).1 rfl).elim
      exact mem_image.mpr ⟨T,mem_filter.mpr ⟨a,xt⟩,(kept T a).symm⟩
    have dis : Disjoint B R := by
      apply disjoint_left.mpr
      intro T ht hr
      exact (mem_insert.mp ht).elim (mem_erase.mp hr).1
        (fun a => disjoint_left.mp apart a (sub hr))
    have available (x y) (xy : ({x,y} : Finset V) ∈ R)
        (sx : (atPt R x).card = Fintype.card D) (sy : (atPt R y).card = Fintype.card D) :
        ∃ i, i ∉ used B b x ∪ used B b y := by
      obtain ⟨i,no⟩ := free x y (sub xy) (full x sx).1 (full y sy).1
      exact ⟨i,fun h => no (union_subset_union (full x sx).2 (full y sy).2 h)⟩
    obtain ⟨f,valid,pin⟩ := ih R (erase_ssubset m) B b good dis (fun T ht => sz T (sub ht))
      (fun x => (card_le_card (incl x)).trans (room x)) available
    have eq : B ∪ R = H ∪ F := by
      ext T
      by_cases h : T = L
      · subst T; simp [B,show L ∈ F from m]
      simp [B,R,h]
    rw [eq] at valid
    exact ⟨f,valid,fun T ht => (pin T (mem_insert_of_mem ht)).trans (congrArg Sum.inl (kept T ht))⟩
theorem absorbCard [Fintype C] (H F : Edges V) (c : Finset V → C) (ok : Valid H c)
    (apart : Disjoint H F) (sz : Pairs F)
    (room : ∀ x, (atPt F x).card ≤ Fintype.card D)
    (small : ∀ x y, {x,y} ∈ F → (atPt F x).card = Fintype.card D →
      (atPt F y).card = Fintype.card D →
      (atPt H x).card + (atPt H y).card < Fintype.card C) :
    ∃ f : Finset V → C ⊕ D, Valid (H ∪ F) f ∧ ∀ T ∈ H, f T = Sum.inl (c T) := by
  apply absorb H F c ok apart sz room
  intro x y xy dx dy
  have bound : (used H c x ∪ used H c y).card < (univ : Finset C).card := by
    rw [card_univ]
    exact ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)).trans_lt
      (small x y xy dx dy)
  obtain ⟨z,_,no⟩ := exists_mem_notMem_of_card_lt_card bound
  exact ⟨z,no⟩
end EFLFan

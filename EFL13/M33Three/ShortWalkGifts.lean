module
public import EFL13.M33Three.ShortWalkHall
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q H R : Family} {c : Line → C} {x y : P}

theorem gifts (ok : Paint (tri Q) c) (f : C → P) (good : ∀ i, f i ∈ avail Q c x i) :
    ∃ b : Line → C, Valid (tri Q ∪ moved Q x f) b := by
  let M := moved Q x f
  have wit (T) (h : T ∈ M) : ∃ i, T = {x,f i} := (mem_filter.mp h).2
  choose i hi using wit
  let b := fun T => if h : T ∈ M then i T h else c T
  have old (T) (t : T ∈ tri Q) : b T = c T := by
    have ne : T ∉ M := by
      intro h
      have := (mem_filter.mp (mem_filter.mp h).1).2
      have := (mem_filter.mp t).2
      omega
    exact dite_eq_right ne
  have free (T) (h : T ∈ M) (p : P) (pt : p ∈ T) (U) (u : U ∈ tri Q) (pu : p ∈ U) :
      b T ≠ b U := by
    have ne : f (i T h) ≠ x := by
      intro eq
      have two := (mem_filter.mp (mem_filter.mp h).1).2
      rw [hi T h,eq] at two
      simp at two
    obtain ⟨l,r⟩ := (mem_filter.mp ((mem_insert.mp (good (i T h))).resolve_left ne)).2
    rw [old U u,show b T = i T h from dite_eq_left h]
    intro e
    have miss : i T h ∈ used (tri Q) c p :=
      mem_image.mpr ⟨U,mem_filter.mpr ⟨u,pu⟩,e.symm⟩
    rw [hi T h] at pt
    simp only [mem_insert,mem_singleton] at pt
    rcases pt with rfl|rfl
    · exact l miss
    exact r miss
  refine ⟨b,?_⟩
  intro p T ht U hu eq
  obtain ⟨mt,pt⟩ := mem_filter.mp ht
  obtain ⟨mu,pu⟩ := mem_filter.mp hu
  rcases mem_union.mp mt with t|t <;> rcases mem_union.mp mu with u|u
  · rw [old T t,old U u] at eq
    by_contra ne
    exact ok T t U u ne ⟨p,mem_inter.mpr ⟨pt,pu⟩⟩ eq
  · exact (free U u p pu T t pt eq.symm).elim
  · exact (free T t p pt U u pu eq).elim
  have e : i T t = i U u := (show b T = i T t from dite_eq_left t).symm.trans
    (eq.trans (show b U = i U u from dite_eq_left u))
  exact (hi T t).trans ((congrArg (fun j => ({x,f j} : Line)) e).trans (hi U u).symm)

theorem enough (top : ∀ p, degree Q p ≤ 3) (rest : ∀ p, p ≠ x → p ≠ y → 3 ≤ degree Q p)
    (f : C → P) : 5 ≤ (ready (tri Q ∪ moved Q x f)).card := by
  let Z := insert y (insert x (univ.image f))
  have small : Z.card ≤ 8 := by
    have m : (univ.image f).card ≤ 6 := by
      have h := card_image_le (s:=univ) (f:=f)
      rw [card_univ,Fintype.card_fin] at h
      exact h
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (Nat.add_le_add_right m 1)) 1)
  have incl : Zᶜ ⊆ ready (tri Q ∪ moved Q x f) := by
    intro p hp
    have h := mem_compl.mp hp
    simp only [Z,mem_insert,not_or] at h
    have e : atPt (tri Q ∪ moved Q x f) p = atPt (tri Q) p := by
      apply Subset.antisymm _ (filter_subset_filter _ subset_union_left)
      intro T ht
      obtain ⟨m,pt⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨(mem_union.mp m).resolve_right ?_,pt⟩
      intro j
      obtain ⟨i,rfl⟩ := (mem_filter.mp j).2
      exact h.2.2 (mem_image.mpr ⟨i,mem_univ _,(mem_singleton.mp
        ((mem_insert.mp pt).resolve_left h.2.1)).symm⟩)
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    unfold d
    rw [e]
    exact le_antisymm (top p) (rest p h.2.1 h.1)
  have n := card_le_card incl
  rw [card_compl,Fintype.card_fin] at n
  omega

theorem thin_two (pair : Pairs R) (rest : ∀ p, p ≠ x → p ≠ y → d R p ≤ 6) : Thin R := by
  have which (p) (dp : d R p = 7) : p = x ∨ p = y := by
    by_contra! h
    have := rest p h.1 h.2
    omega
  intro p q r hp hq hr pq pr
  have ne (s) (e : ({p,s} : Line) ∈ R) : p ≠ s := by
    rintro rfl
    have := pair _ e
    simp at this
  have nq := ne q pq
  have nr := ne r pr
  rcases which p hp with e|e <;> rcases which q hq with j|j <;>
    rcases which r hr with k|k <;> first | exact j.trans k.symm | exact (nq (e.trans j.symm)).elim | exact (nr (e.trans k.symm)).elim
end EFL13M33Three.Outside.Regular.Walk

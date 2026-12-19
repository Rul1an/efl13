module
public import EFL13.M33Three.LeafBand
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}

theorem paintBand {f : P → P} (valid : Valid H c) (sub : A ⊆ L)
    (inj : Set.InjOn f ↑A) (out : ∀ x ∈ A, f x ∉ L)
    (fresh : ∀ x ∈ A, i ∉ used H c x ∧ i ∉ used H c (f x))
    (dis : Disjoint H (band A f)) :
    ∃ b : Line → C, Valid (H ∪ band A f) b ∧
      ∀ p : P, ∀ j : C, j ≠ i → (j ∈ used (H ∪ band A f) b p ↔ j ∈ used H c p) := by
  let M := band A f
  let b := fun T => if T ∈ M then i else c T
  have old (T) (ht : T ∈ H) : b T = c T :=
    ite_eq_right (fun m => disjoint_left.mp dis ht m)
  have different (p : P) (T) (t : T ∈ M) (pt : p ∈ T) (U) (u : U ∈ H) (pu : p ∈ U) :
      b T ≠ b U := by
    rw [old U u,show b T = i from ite_eq_left t]
    intro e
    have m : i ∈ used H c p := mem_image.mpr ⟨U,mem_filter.mpr ⟨u,pu⟩,e.symm⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp t
    rw [mem_insert,mem_singleton] at pt
    rcases pt with rfl|rfl
    · exact (fresh _ hx).1 m
    exact (fresh _ hx).2 m
  refine ⟨b,?_,?_⟩
  · intro p T ht U hu eq
    obtain ⟨m,pt⟩ := mem_filter.mp ht
    obtain ⟨n,pu⟩ := mem_filter.mp hu
    rcases mem_union.mp m with t|t <;> rcases mem_union.mp n with u|u
    · rw [old T t,old U u] at eq
      exact valid p (mem_filter.mpr ⟨t,pt⟩) (mem_filter.mpr ⟨u,pu⟩) eq
    · exact (different p U u pu T t pt eq.symm).elim
    · exact (different p T t pt U u pu eq).elim
    obtain ⟨x,hx,rfl⟩ := mem_image.mp t
    obtain ⟨y,hy,rfl⟩ := mem_image.mp u
    suffices x = y by rw [this]
    rw [mem_insert,mem_singleton] at pt pu
    rcases pt with a|a <;> rcases pu with h|h
    · exact a.symm.trans h
    · exact (out y hy ((a.symm.trans h) ▸ sub hx)).elim
    · exact (out x hx ((h.symm.trans a) ▸ sub hy)).elim
    exact inj hx hy (a.symm.trans h)
  intro p j ne
  constructor
  · intro h
    obtain ⟨T,ht,t⟩ := mem_image.mp h
    obtain ⟨a,pt⟩ := mem_filter.mp ht
    have m := (mem_union.mp a).resolve_right (fun k => ne (t.symm.trans (ite_eq_left k)))
    exact mem_image.mpr ⟨T,mem_filter.mpr ⟨m,pt⟩,(old _ m).symm.trans t⟩
  intro h
  obtain ⟨T,ht,t⟩ := mem_image.mp h
  obtain ⟨m,pt⟩ := mem_filter.mp ht
  exact mem_image.mpr ⟨T,mem_filter.mpr ⟨mem_union_left _ m,pt⟩,(old _ m).trans t⟩

def rows (L : Line) (H R : Family) (c : Line → C) (i : C) :=
  L.filter fun x => 8 ≤ d R x ∧ i ∉ used H c x

structure Ready (L : Line) (H R : Family) (c : Line → C) (T : Finset C) : Prop where
  valid : Valid H c
  pair : Pairs R
  dis : Disjoint H R
  cross : Across L R
  rest : ∀ x ∉ L, d R x ≤ 6
  offers : ∀ i ∈ T, Many L H c i
  funds : ∀ x ∈ L, d R x ≤ 7 + (T \ used H c x).card
  wide : ∀ i ∈ T, rows L H R c i = L → Wide L R

theorem priority (L : Line) (H R : Family) (c : Line → C) {T : Finset C} (pos : T.Nonempty) :
    ∃ i ∈ T, ∀ j ∈ T, rows L H R c j = L → rows L H R c i = L := by
  by_cases some : ∃ j ∈ T, rows L H R c j = L
  · obtain ⟨j,h,e⟩ := some
    exact ⟨j,h,fun _ _ _ => e⟩
  obtain ⟨i,hi⟩ := pos
  exact ⟨i,hi,fun j hj e => (some ⟨j,hj,e⟩).elim⟩

end EFL13M33Three.Outside.Regular.Leaf

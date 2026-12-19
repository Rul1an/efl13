module
public import EFL13.M33Three.ShortSparePair
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q H R : Family} {c : Line → C} {x y : P}

theorem tracedGifts (ok : Paint (tri Q) c) (f : C → P) (good : ∀ i, f i ∈ avail Q c x i) :
    ∃ b : Line → C, Valid (tri Q ∪ moved Q x f) b ∧
      ∀ p : P, ∀ j ∈ used (tri Q ∪ moved Q x f) b p,
        j ∈ used (tri Q) c p ∨ p = x ∨ p = f j := by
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
  refine ⟨b,?_,?_⟩
  case refine_2 =>
    intro p j m
    obtain ⟨T,ht,rfl⟩ := mem_image.mp m
    obtain ⟨h,pt⟩ := mem_filter.mp ht
    rcases mem_union.mp h with t|t
    · exact .inl (mem_image.mpr ⟨T,mem_filter.mpr ⟨t,pt⟩,(old T t).symm⟩)
    rw [hi T t,mem_insert,mem_singleton] at pt
    rw [show b T = i T t from dite_eq_left t]
    exact .inr pt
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


def Spare (H R : Family) (b : Line → C) (y : P) (i : C) :=
  i ∉ used H b y ∧ ∃ B : Line, B.card ≤ 7 ∧ ∀ p : P, ({y,p} : Line) ∈ R → i ∈ used H b p → p ∈ B

theorem spareOfTrace {f : C → P} {b : Line → C}
    (trace : ∀ p : P, ∀ j ∈ used (tri Q ∪ moved Q x f) b p,
        j ∈ used (tri Q) c p ∨ p = x ∨ p = f j)
    (inj : Function.Injective f) {i z : C} (xy : x ≠ y) (fz : f z = y)
    (iz : i ≠ z) (free : i ∉ used (tri Q) c y) (few : (zoneOf Q c i).card ≤ 6) :
    Spare (tri Q ∪ moved Q x f) (pairs Q \ moved Q x f) b y i := by
  constructor
  · intro m
    rcases trace _ _ m with h|h|h
    · exact free h
    · exact xy h.symm
    exact iz (inj (h.symm.trans fz.symm))
  refine ⟨insert (f i) (zoneOf Q c i),(card_insert_le _ _).trans (by omega),?_⟩
  intro p e m
  rcases trace p i m with h|h|h
  · obtain ⟨T,ht,eq⟩ := mem_image.mp h
    exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨T,mem_filter.mpr
      ⟨(mem_filter.mp ht).1,eq⟩,(mem_filter.mp ht).2⟩))
  · subst p
    exact ((mem_sdiff.mp e).2 (mem_filter.mpr ⟨(mem_sdiff.mp e).1,z,by rw [fz,pair_comm]⟩)).elim
  exact mem_insert.mpr (.inl h)
end EFL13M33Three.Outside.Regular.Walk

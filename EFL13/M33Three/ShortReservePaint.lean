module
public import EFL13.M33Three.ShortReserveMatch
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q H R : Family} {c : Line → C} {x y : P}

theorem protectedGifts {z : C} (ok : Paint (tri Q) c) (f : C → P) (good : ∀ i, f i ∈ avail Q c x i) (held : f z = x) :
    ∃ b : Line → C, Valid (tri Q ∪ moved Q x f) b ∧ ∀ T ∈ tri Q ∪ moved Q x f, b T = z → T ∈ tri Q ∧ c T = z := by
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
  have saved (T) (ht : T ∈ tri Q ∪ moved Q x f) (eq : b T = z) : T ∈ tri Q ∧ c T = z := by
    rcases mem_union.mp ht with t|t
    · exact ⟨t,(old T t).symm.trans eq⟩
    have e : i T t = z := (show b T = i T t from dite_eq_left t).symm.trans eq
    have two := (mem_filter.mp (mem_filter.mp t).1).2
    rw [hi T t,e,held] at two
    simp at two
  refine ⟨b,?_,saved⟩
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

theorem specified (c : Line → Fin 6) (ok : Valid H c)
    (fresh : ({x,y} : Line) ∉ H) {z : Fin 6} (miss : z ∉ (atPt H x ∪ atPt H y).image c) :
    ∃ b : Line → Fin 6, Valid (insert {x,y} H) b ∧ ∀ T ∈ H, b T = c T := by
  let L : Line := {x,y}
  let b := fun T => if T = L then z else c T
  have keep (T) (ht : T ∈ H) : b T = c T :=
    ite_eq_right (fun e : T = L => fresh (show L ∈ H from e ▸ ht))
  have apart (p : P) (pl : p ∈ L) (T) (ht : T ∈ H) (pt : p ∈ T) : b L ≠ b T := by
    rw [keep _ ht,show b L = z from ite_eq_left rfl]
    intro e
    apply miss
    refine mem_image.mpr ⟨T,mem_union.mpr ?_,e.symm⟩
    simp only [L,mem_insert,mem_singleton] at pl
    rcases pl with rfl|rfl
    · exact .inl (mem_filter.mpr ⟨ht,pt⟩)
    · exact .inr (mem_filter.mpr ⟨ht,pt⟩)
  refine ⟨b,?_,keep⟩
  intro p T ht U hu eq
  obtain ⟨mt,pt⟩ := mem_filter.mp ht
  obtain ⟨mu,pu⟩ := mem_filter.mp hu
  rcases mem_insert.mp mt with rfl|a <;> rcases mem_insert.mp mu with rfl|j
  · rfl
  · exact (apart p pt U j pu eq).elim
  · exact (apart p pu T a pt eq.symm).elim
  rw [keep T a,keep U j] at eq
  exact ok p (mem_filter.mpr ⟨a,pt⟩) (mem_filter.mpr ⟨j,pu⟩) eq

end EFL13M33Three.Outside.Regular.Walk

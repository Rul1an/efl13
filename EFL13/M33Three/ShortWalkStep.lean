module
public import EFL13.M33Three.ShortWalk
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {H R : Family} {x y : P} {U : Line}

/-- Finished paths have no further neighbours of degree eight.
Among their endpoints only the two ends of the same path can meet. -/
structure Closed (R : Family) (U : Line) : Prop where
  full : ∀ p ∈ U, d R p = 7
  keep : ∀ p ∈ U, ∀ q, ({p,q} : Line) ∈ R → 7 ≤ d R q → q ∈ U
  lone : ∀ p ∈ U, ∀ q ∈ U, ∀ r ∈ U, ({p,q} : Line) ∈ R → ({p,r} : Line) ∈ R → q = r

def Framed (R : Family) :=
  ∃ U, Closed R U ∧ ∃ a b : P, ∀ p, d R p = 7 → p ∉ U → p = a ∨ p = b

theorem Closed.drop (h : Closed R U) (edge : ({x,y} : Line) ∈ R) (hx : d R x = 8) :
    Closed (R.erase {x,y}) U := by
  have nx : x ∉ U := fun m => by have := h.full x m; omega
  have ny : y ∉ U := fun m => nx (h.keep y m x (by rw [pair_comm]; exact edge) (by omega))
  constructor
  · intro p hp
    have e := dec edge p
    have ne : ¬ (p = x ∨ p = y) := not_or.mpr ⟨fun a => nx (a ▸ hp),fun a => ny (a ▸ hp)⟩
    rw [ite_eq_right ne,h.full p hp] at e
    omega
  · intro p hp q pq hq
    exact h.keep p hp q (mem_erase.mp pq).2 (by have := dec edge q; omega)
  · intro p hp q hq r hr pq pr
    exact h.lone p hp q hq r hr (mem_erase.mp pq).2 (mem_erase.mp pr).2

theorem Framed.thin (pair : Pairs R) (f : Framed R) : Thin R := by
  obtain ⟨U,h,a,b,ends⟩ := f
  intro p q r hp hq hr pq pr
  by_cases m : p ∈ U
  · exact h.lone p m q (h.keep p m q pq hq.ge) r (h.keep p m r pr hr.ge) pq pr
  have qn : q ∉ U := fun n => m (h.keep q n p (by rw [pair_comm]; exact pq) hp.ge)
  have rn : r ∉ U := fun n => m (h.keep r n p (by rw [pair_comm]; exact pr) hp.ge)
  have ne (s) (e : ({p,s} : Line) ∈ R) : p ≠ s := by
    rintro rfl
    have := pair _ e
    simp at this
  have nq := ne q pq
  have nr := ne r pr
  rcases ends p hp m with e|e <;> rcases ends q hq qn with j|j <;>
    rcases ends r hr rn with k|k <;> first | exact j.trans k.symm | exact (nq (e.trans j.symm)).elim | exact (nr (e.trans k.symm)).elim

def Room (H R : Family) :=
  ∀ p, d R p ≤ 8 ∧ (d R p = 8 → d H p = 2) ∧ (d R p = 7 → d H p ≤ 3)

theorem step (pair : Pairs R) (room : Room H R) (f : Framed R)
    (many : 5 ≤ (ready H).card) (more : ∃ p, d R p = 8) :
    ∃ x y : P, ({x,y} : Line) ∈ R ∧ d R x = 8 ∧ d H y ≤ 3 ∧ Framed (R.erase {x,y}) := by
  by_cases busy : ∃ y, exposed R y
  · obtain ⟨y,dy,x,dx,e⟩ := busy
    refine ⟨x,y,e,dx,(room y).2.2 dy,?_⟩
    obtain ⟨U,h,a,b,ends⟩ := f
    have ny : y ∉ U := fun m => by
      have := h.full x (h.keep y m x (by rw [pair_comm]; exact e) (by omega))
      omega
    obtain ⟨z,hz⟩ : ∃ z, ∀ p, d R p = 7 → p ∉ U → p ≠ y → p = z := by
      rcases ends y dy ny with ey|ey
      · exact ⟨b,fun p dp np ne => (ends p dp np).resolve_left (ey ▸ ne)⟩
      exact ⟨a,fun p dp np ne => (ends p dp np).resolve_right (ey ▸ ne)⟩
    refine ⟨U,h.drop e dx,x,z,?_⟩
    intro p dp np
    have hp := dec e p
    by_cases px : p = x
    · exact .inl px
    have py : p ≠ y := by rintro rfl; simp [dp,dy] at hp
    rw [ite_eq_right (not_or.mpr ⟨px,py⟩)] at hp
    exact .inr (hz p (by omega) np py)
  obtain ⟨x,dx⟩ := more
  obtain ⟨y,e,hy⟩ := hit pair dx ((room x).2.1 dx) many
  let V := univ.filter (fun p => d R p = 7)
  have mem (p) : p ∈ V ↔ d R p = 7 := by simp [V]
  have v : Closed R V := by
    constructor
    · exact fun p hp => (mem p).mp hp
    · intro p hp q pq ge
      apply (mem q).mpr
      by_contra ne
      exact busy ⟨p,(mem p).mp hp,q,by have := (room q).1; omega,by rw [pair_comm]; exact pq⟩
    · intro p hp q hq r hr
      exact f.thin pair p q r ((mem p).mp hp) ((mem q).mp hq) ((mem r).mp hr)
  refine ⟨x,y,e,dx,hy.le,V,v.drop e dx,x,y,?_⟩
  intro p dp np
  by_contra ne
  have eq := dec e p
  rw [ite_eq_right ne] at eq
  exact np ((mem p).mpr (by omega))
end EFL13M33Three.Outside.Regular.Walk

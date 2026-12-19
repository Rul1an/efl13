module
public import EFL13.M33Three.LeafTableJobCoverFive
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

open DoubleStar Sharp

theorem oneLeft (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ p, degree Q p ≤ 4) (sep : apart Q)
    (no : ¬ Colorable Q) : Census Q 0 3 2 6 2 ∧ Six (tri Q) ∧ ¬ ∃ F, Plane Q F := by
  obtain ⟨h,six,f⟩ := pairLeft lin sz cap t top sep no
  refine ⟨h.resolve_right ?_,six,f⟩
  rintro ⟨x,y,z,_⟩
  apply no
  apply byCountsSlim lin sz cap t.le six Job.permit01222 (by decide)
  intro d h
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> simp only [x,y,z] <;> decide

theorem isolated (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ p, degree Q p ≤ 4) (sep : apart Q)
    (iso : ∃ p, degree Q p = 0) : Colorable Q := by
  by_contra no
  obtain ⟨p,hp⟩ := iso
  have n := (oneLeft lin sz cap t top sep no).1.1
  have a : p ∈ univ.filter (fun x => degree Q x = 0) := mem_filter.mpr ⟨mem_univ _,hp⟩
  rw [card_eq_zero.mp n] at a
  exact notMem_empty _ a

def PendingOne (Q : Family) := count Q 3 = 11 → (∀ p, degree Q p ≤ 4) → apart Q →
  Census Q 0 3 2 6 2 ∧ Six (tri Q) ∧ ¬ ∃ F, Plane Q F

theorem reduceOne (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (rest : Outstanding Q → PendingOne Q → Colorable Q) : Colorable Q := by
  apply Sharp.reduce lin lo hi sz cap
  intro o
  by_contra no
  exact no (rest o (fun t top sep => oneLeft lin sz cap t top sep no))

end Table
end EFL13M33Three.Outside.Regular.Leaf

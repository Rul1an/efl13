module
public import EFL13.M33Three.LeafTableRectEnd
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

def TwoRows (Q : Family) :=
  (number Q 0 = 2 ∧ number Q 1 = 0 ∧ number Q 2 = 2) ∨
  (number Q 0 = 1 ∧ number Q 1 = 1 ∧ number Q 2 = 2)

theorem lowRows (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 ≤ 11) (six : Six (tri Q)) (rows : TwoRows Q) : Colorable Q := by
  rcases rows with ⟨x,y,z⟩|⟨x,y,z⟩
  · apply byCounts lin sz cap t six allow0022 (by decide)
    intro d h
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> simp only [x,y,z] <;> decide
  · apply byCounts lin sz cap t six allow0122 (by decide)
    intro d h
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> simp only [x,y,z] <;> decide

def RestFive (Q : Family) :=
  Census Q 0 3 1 8 1 ∨
  Census Q 0 3 2 6 2 ∨
  Census Q 0 4 0 7 2 ∨
  Census Q 1 1 3 6 2 ∨
  Census Q 1 2 1 7 2

theorem half (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ p, degree Q p ≤ 4) (sep : apart Q)
    (no : ¬ Colorable Q) : RestFive Q ∧ Six (tri Q) ∧ ¬ ∃ F, Plane Q F := by
  obtain ⟨h,six,f⟩ := seven lin sz cap t top sep no
  have n : ¬ TwoRows Q := fun u => no (lowRows lin sz cap t.le six u)
  refine ⟨?_,six,f⟩
  unfold Seven at h
  unfold RestFive
  rcases h with a|b|c|d|e|g|i
  · exact .inl a
  · exact (n (.inr ⟨b.1,b.2.1,b.2.2.1⟩)).elim
  · exact .inr (.inl c)
  · exact .inr (.inr (.inl d))
  · exact .inr (.inr (.inr (.inl e)))
  · exact .inr (.inr (.inr (.inr g)))
  · exact (n (.inl ⟨i.1,i.2.1,i.2.2.1⟩)).elim

def PendingFive (Q : Family) := count Q 3 = 11 → (∀ p, degree Q p ≤ 4) → apart Q →
  RestFive Q ∧ Six (tri Q) ∧ ¬ ∃ F, Plane Q F

theorem reduceFive (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (rest : Outstanding Q → PendingFive Q → Colorable Q) : Colorable Q := by
  apply Sharp.reduce lin lo hi sz cap
  intro o
  by_contra no
  exact no (rest o (fun t top sep => half lin sz cap t top sep no))

end Table
end EFL13M33Three.Outside.Regular.Leaf

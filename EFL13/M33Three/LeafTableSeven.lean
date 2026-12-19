module
public import EFL13.M33Three.LeafTableLabel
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

def Three (Q : Family) :=
  (number Q 0 = 2 ∧ number Q 1 = 0 ∧ number Q 2 = 1) ∨
  (number Q 0 = 2 ∧ number Q 1 = 1 ∧ number Q 2 = 0) ∨
  (number Q 0 = 1 ∧ number Q 1 = 2 ∧ number Q 2 = 0)

theorem tripleLow (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 ≤ 11) (six : Six (tri Q)) (three : Three Q) : Colorable Q := by
  rcases three with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩
  · apply byCounts lin sz cap t six allow002 (by decide)
    intro d h
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> simp only [x,y,z] <;> decide
  · apply byCounts lin sz cap t six allow001 (by decide)
    intro d h
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> simp only [x,y,z] <;> decide
  · apply byCounts lin sz cap t six allow011 (by decide)
    intro d h
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;> simp only [x,y,z] <;> decide

def Seven (Q : Family) :=
  Census Q 0 3 1 8 1 ∨
  Census Q 1 1 2 8 1 ∨
  Census Q 0 3 2 6 2 ∨
  Census Q 0 4 0 7 2 ∨
  Census Q 1 1 3 6 2 ∨
  Census Q 1 2 1 7 2 ∨
  Census Q 2 0 2 7 2

theorem seven (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ p, degree Q p ≤ 4) (sep : apart Q)
    (no : ¬ Colorable Q) : Seven Q ∧ Six (tri Q) ∧ ¬ ∃ F, Plane Q F := by
  obtain ⟨h,six,f⟩ := ten lin sz cap t top sep no
  have n : ¬ Three Q := fun u => no (tripleLow lin sz cap t.le six u)
  refine ⟨?_,six,f⟩
  unfold Three at n
  unfold Ten Census at h
  unfold Seven Census
  rcases h with a|b|c|d|e|g|i|j|k|l
  · exact .inl a
  · exact .inr (.inl b)
  · exact (n (.inr (.inr ⟨c.1,c.2.1,c.2.2.1⟩))).elim
  · exact (n (.inl ⟨d.1,d.2.1,d.2.2.1⟩)).elim
  · exact .inr (.inr (.inl e))
  · exact .inr (.inr (.inr (.inl g)))
  · exact .inr (.inr (.inr (.inr (.inl i))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl j)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr k)))))
  · exact (n (.inr (.inl ⟨l.1,l.2.1,l.2.2.1⟩))).elim

def Pending (Q : Family) := count Q 3 = 11 → (∀ p, degree Q p ≤ 4) → apart Q →
  Seven Q ∧ Six (tri Q) ∧ ¬ ∃ F, Plane Q F

theorem narrow (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (rest : Outstanding Q → Pending Q → Colorable Q) : Colorable Q := by
  apply Sharp.reduce lin lo hi sz cap
  intro o
  by_contra no
  exact no (rest o (fun t top sep => seven lin sz cap t top sep no))

end Table
end EFL13M33Three.Outside.Regular.Leaf

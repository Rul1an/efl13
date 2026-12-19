module
public import EFL13.M33Three.LeafTableBoxes
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

abbrev I3 := Fin 3
def row {α : Type} (x y z : α) (a : I3) := if a = 0 then x else if a = 1 then y else z
def graph (k : Bool) (a b : I3) := a ≠ b ∧ (a = 0 ∨ b = 0 ∨ k = true)
instance (k : Bool) : DecidableRel (graph k) := fun _ _ => by unfold graph; infer_instance

theorem index3 : ∀ i : I3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
theorem clear {G : I3 → I3 → Prop} {F : I3 → Finset C}
    (h : Local G F) (z : F 0 = ∅) (k : Bool) (e : G 1 2 ↔ k = true) : G = graph k := by
  have full (b : I3) (n : 0 ≠ b) : G 0 b := by
    by_contra no
    obtain ⟨i,u,_⟩ := h.share 0 b n no
    rw [z] at u
    exact notMem_empty _ u
  have s (a b) : G a b ↔ G b a := ⟨h.rev _ _,h.rev _ _⟩
  have h1 := full 1 (by decide)
  have h2 := full 2 (by decide)
  have r1 := h.rev _ _ h1
  have r2 := h.rev _ _ h2
  have r3 := (s 2 1).trans e
  funext a b
  apply propext
  rcases index3 a with rfl|rfl|rfl <;> rcases index3 b with rfl|rfl|rfl <;>
    simp [graph,h.irr,h1,h2,r1,r2,e,r3]

def triB (x y z : Option C) : I3 → I3 → Option C :=
  row (row none x y) (row x none z) (row y z none)

end Table
end EFL13M33Three.Outside.Regular.Leaf

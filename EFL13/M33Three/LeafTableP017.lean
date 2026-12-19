module
public import EFL13.M33Three.LeafTableThree
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}
def k017A0 : I3 → Finset C := (row {4} {5} {0,1,2})
theorem k017H0 : Check (graph true) (row 0 0 1) k017A0 (triB (some 3) (some 5) (some 4)) (row {0,1,2} {0,1,2} {3}) := by decide
def k017A1 : I3 → Finset C := (row {1} {5} {0,3,4})
theorem k017H1 : Check (graph true) (row 0 0 1) k017A1 (triB (some 4) (some 5) (some 2)) (row {0,2,3} {0,1,3} {1}) := by decide
def k017A2 : I3 → Finset C := (row {2} {4} {0,1,5})
theorem k017H2 : Check (graph true) (row 0 0 1) k017A2 (triB (some 5) (some 4) (some 3)) (row {0,1,3} {0,1,2} {2}) := by decide
theorem k017all : ∀ j : C,
    (∀ a : I3, (row ∅ ∅ {j}) a ⊆ k017A0 a) ∨
    (∀ a : I3, (row ∅ ∅ {j}) a ⊆ k017A1 a) ∨
    (∀ a : I3, (row ∅ ∅ {j}) a ⊆ k017A2 a) := by decide

theorem k017ready (j : C) (h : ∀ a, ((row ∅ ∅ {j}) a : Finset C).card = row 0 0 1 a) :
    Works (graph true) (row ∅ ∅ {j}) pale := by
  rcases k017all j with k|k|k
  · exact box k017H0 h k
  · exact box k017H1 h k
  · exact box k017H2 h k


end Table
end EFL13M33Three.Outside.Regular.Leaf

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
def k027A0 : I3 → Finset C := (row {4} {5} {0,1,2,3})
theorem k027H0 : Check (graph true) (row 0 0 2) k027A0 (triB (some 3) (some 5) (some 4)) (row {0,1,2} {0,1,2} ∅) := by decide
def k027A1 : I3 → Finset C := (row {4} {4} {0,1,4,5})
theorem k027H1 : Check (graph true) (row 0 0 2) k027A1 (triB (some 5) (some 3) (some 2)) (row {0,1,2} {0,1,3} ∅) := by decide
def k027A2 : I3 → Finset C := (row {4} {4} {2,3,4,5})
theorem k027H2 : Check (graph true) (row 0 0 2) k027A2 (triB (some 5) (some 1) (some 0)) (row {0,2,3} {1,2,3} ∅) := by decide
theorem k027all : ∀ i j : C,
    (∀ a : I3, (row ∅ ∅ {i,j}) a ⊆ k027A0 a) ∨
    (∀ a : I3, (row ∅ ∅ {i,j}) a ⊆ k027A1 a) ∨
    (∀ a : I3, (row ∅ ∅ {i,j}) a ⊆ k027A2 a) := by decide

theorem k027ready (i j : C) (h : ∀ a, ((row ∅ ∅ {i,j}) a : Finset C).card = row 0 0 2 a) :
    Works (graph true) (row ∅ ∅ {i,j}) pale := by
  rcases k027all i j with k|k|k
  · exact box k027H0 h k
  · exact box k027H1 h k
  · exact box k027H2 h k


end Table
end EFL13M33Three.Outside.Regular.Leaf

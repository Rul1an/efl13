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
def k113A0 : I3 → Finset C := (row {3} {0,2,4} {0,1,5})
theorem k113H0 : Check (graph false) (row 0 1 1) k113A0 (triB (some 5) (some 4) none) (row {0,1,2} {1,3} {2,3}) := by decide
def k113A1 : I3 → Finset C := (row {3} {1,2,4} {0,1,5})
theorem k113H1 : Check (graph false) (row 0 1 1) k113A1 (triB (some 5) (some 4) none) (row {0,1,2} {0,3} {2,3}) := by decide
def k113A2 : I3 → Finset C := (row {3} {1,2,4} {0,2,5})
theorem k113H2 : Check (graph false) (row 0 1 1) k113A2 (triB (some 5) (some 4) none) (row {0,1,2} {0,3} {1,3}) := by decide
def k113A3 : I3 → Finset C := (row {2} {1,3,4} {0,3,5})
theorem k113H3 : Check (graph false) (row 0 1 1) k113A3 (triB (some 5) (some 4) none) (row {0,1,3} {0,2} {1,2}) := by decide
def k113A4 : I3 → Finset C := (row {4} {1,2,4} {0,4,5})
theorem k113H4 : Check (graph false) (row 0 1 1) k113A4 (triB (some 5) (some 3) none) (row {0,1,2} {0,3} {1,2}) := by decide
def k113A5 : I3 → Finset C := (row {5} {1,2,5} {0,4,5})
theorem k113H5 : Check (graph false) (row 0 1 1) k113A5 (triB (some 4) (some 3) none) (row {0,1,2} {0,3} {1,2}) := by decide
theorem k113all : ∀ j : C,
    (∀ a : I3, (row ∅ {j} {j}) a ⊆ k113A0 a) ∨
    (∀ a : I3, (row ∅ {j} {j}) a ⊆ k113A1 a) ∨
    (∀ a : I3, (row ∅ {j} {j}) a ⊆ k113A2 a) ∨
    (∀ a : I3, (row ∅ {j} {j}) a ⊆ k113A3 a) ∨
    (∀ a : I3, (row ∅ {j} {j}) a ⊆ k113A4 a) ∨
    (∀ a : I3, (row ∅ {j} {j}) a ⊆ k113A5 a) := by decide

theorem k113ready (j : C) (h : ∀ a, ((row ∅ {j} {j}) a : Finset C).card = row 0 1 1 a) :
    Works (graph false) (row ∅ {j} {j}) pale := by
  rcases k113all j with k|k|k|k|k|k
  · exact box k113H0 h k
  · exact box k113H1 h k
  · exact box k113H2 h k
  · exact box k113H3 h k
  · exact box k113H4 h k
  · exact box k113H5 h k


end Table
end EFL13M33Three.Outside.Regular.Leaf

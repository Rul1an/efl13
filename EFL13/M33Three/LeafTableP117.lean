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
def k117A0 : I3 → Finset C := (row {3} {0,2,4} {0,1,5})
theorem k117H0 : Check (graph true) (row 0 1 1) k117A0 (triB (some 5) (some 4) (some 3)) (row {0,1,2} {1} {2}) := by decide
def k117A1 : I3 → Finset C := (row {2} {1,3,5} {0,1,4})
theorem k117H1 : Check (graph true) (row 0 1 1) k117A1 (triB (some 4) (some 5) (some 2)) (row {0,1,3} {0} {3}) := by decide
def k117A2 : I3 → Finset C := (row {1} {0,2,5} {2,3,4})
theorem k117H2 : Check (graph true) (row 0 1 1) k117A2 (triB (some 4) (some 5) (some 1)) (row {0,2,3} {3} {0}) := by decide
def k117A3 : I3 → Finset C := (row {0} {1,3,4} {2,3,5})
theorem k117H3 : Check (graph true) (row 0 1 1) k117A3 (triB (some 5) (some 4) (some 0)) (row {1,2,3} {2} {1}) := by decide
def k117A4 : I3 → Finset C := (row {4} {1,3,4} {0,4,5})
theorem k117H4 : Check (graph true) (row 0 1 1) k117A4 (triB (some 5) (some 3) (some 2)) (row {0,1,2} {0} {1}) := by decide
def k117A5 : I3 → Finset C := (row {5} {1,3,5} {0,4,5})
theorem k117H5 : Check (graph true) (row 0 1 1) k117A5 (triB (some 4) (some 3) (some 2)) (row {0,1,2} {0} {1}) := by decide
theorem k117all : ∀ i j : C,
    (∀ a : I3, (row ∅ {i} {j}) a ⊆ k117A0 a) ∨
    (∀ a : I3, (row ∅ {i} {j}) a ⊆ k117A1 a) ∨
    (∀ a : I3, (row ∅ {i} {j}) a ⊆ k117A2 a) ∨
    (∀ a : I3, (row ∅ {i} {j}) a ⊆ k117A3 a) ∨
    (∀ a : I3, (row ∅ {i} {j}) a ⊆ k117A4 a) ∨
    (∀ a : I3, (row ∅ {i} {j}) a ⊆ k117A5 a) := by decide

theorem k117ready (i j : C) (h : ∀ a, ((row ∅ {i} {j}) a : Finset C).card = row 0 1 1 a) :
    Works (graph true) (row ∅ {i} {j}) pale := by
  rcases k117all i j with k|k|k|k|k|k
  · exact box k117H0 h k
  · exact box k117H1 h k
  · exact box k117H2 h k
  · exact box k117H3 h k
  · exact box k117H4 h k
  · exact box k117H5 h k


end Table
end EFL13M33Three.Outside.Regular.Leaf

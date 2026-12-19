module
public import EFL13.M33Three.LeafTableJobRoom
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}
namespace Job
variable {n k : ℕ} {S : Scheme n k} {D : Fin n → ℕ} {A : Fin n → Finset C} {E : Fin n → Fin n → Prop}

def rectangle5 : Scheme 5 9 :=
  ⟨(quint (quint none none none (some 0) (some 3)) (quint none none none (some 1) (some 4)) (quint none none none (some 2) (some 5)) (quint (some 0) (some 1) (some 2) none none) (quint (some 3) (some 4) (some 5) none none)),
    (quint {6} {7} {8} ∅ ∅),
    (quint {0,3,6} {1,4,7} {2,5,8} {0,1,2} {3,4,5}),
    {6,7,8},
    (fun i => if i = 0 then {0,3} else if i = 1 then {1,3} else if i = 2 then {2,3} else if i = 3 then {0,4} else if i = 4 then {1,4} else if i = 5 then {2,4} else if i = 6 then {0} else if i = 7 then {1} else {2}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0} else if i = 4 then {1,3} else if i = 5 then {2,3,4} else if i = 6 then {0,3} else if i = 7 then {1,4,6} else {2,5,6,7})⟩

theorem geo492 : cells (adj (quint {3,4} {3,4} {3,4} {0,1,2} {0,1,2})) (quint 1 1 1 2 2) rectangle5 := by decide
theorem geo1004 : cells (adj (quint {3,4} {3,4} {3,4} {0,1,2,4} {0,1,2,3})) (quint 1 1 1 2 2) rectangle5 := by decide
def star5 : Scheme 5 8 :=
  ⟨(quint (quint none (some 4) (some 5) (some 0) none) (quint (some 4) none none (some 1) none) (quint (some 5) none none (some 2) none) (quint (some 0) (some 1) (some 2) none (some 3)) (quint none none none (some 3) none)),
    (quint ∅ {6} {7} ∅ ∅),
    (quint {0,4,5} {1,4,6} {2,5,7} {0,1,2,3} {3}),
    {6,7},
    (fun i => if i = 0 then {0,3} else if i = 1 then {1,3} else if i = 2 then {2,3} else if i = 3 then {3,4} else if i = 4 then {0,1} else if i = 5 then {0,2} else if i = 6 then {1} else {2}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,1,2} else if i = 4 then {0,1} else if i = 5 then {0,2,4} else if i = 6 then {1,4} else {2,5,6})⟩

theorem geo679 : cells (adj (quint {1,2,3} {0,3} {0,3} {0,1,2,4} {3})) (quint 1 1 1 2 2) star5 := by decide

end Job
end EFL13M33Three.Outside.Regular.Leaf.Table

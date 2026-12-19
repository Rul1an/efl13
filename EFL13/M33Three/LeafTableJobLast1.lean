module
public import EFL13.M33Three.LeafTableJobRow5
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

def s11122m91 : Scheme 5 5 :=
  ⟨(quint (quint none (some 4) (some 1) none (some 0)) (quint (some 4) none (some 0) none (some 1)) (quint (some 1) (some 0) none none none) (quint none none none none none) (quint (some 0) (some 1) none none none)),
    (quint ∅ ∅ {2} {3} ∅),
    (quint {0,1,4} {0,1,4} {0,1,2} {3} {0,1}),
    {2,3},
    (quint {0,1,4} {0,1,4} {2} {3} {0,1}),
    (quint ∅ {0} {0,1} {2} {0,1})⟩
theorem s11122m91ok : slim (adj (quint {1,2,4} {0,2,4} {0,1} ∅ {0,1})) (quint 1 1 1 2 2) s11122m91 := by decide

def s11122m95 : Scheme 5 4 :=
  ⟨(quint (quint none (some 3) (some 1) (some 2) (some 0)) (quint (some 3) none (some 2) none (some 1)) (quint (some 1) (some 2) none none none) (quint (some 2) none none none none) (quint (some 0) (some 1) none none none)),
    (quint ∅ ∅ {0} ∅ ∅),
    (quint {0,1,2,3} {1,2,3} {0,1,2} {2} {0,1}),
    {0},
    (quad {0,4} {0,1,4} {0,3} {0,1}),
    (quad ∅ {0} {0,1} {0,1,2})⟩
theorem s11122m95ok : slim (adj (quint {1,2,3,4} {0,2,4} {0,1} {0} {0,1})) (quint 1 1 1 2 2) s11122m95 := by decide

def s11122m115 : Scheme 5 5 :=
  ⟨(quint (quint none (some 4) (some 2) none none) (quint (some 4) none (some 0) (some 2) (some 3)) (quint (some 2) (some 0) none none none) (quint none (some 2) none none none) (quint none (some 3) none none none)),
    (quint {0} ∅ {1} ∅ ∅),
    (quint {0,2,4} {0,2,3,4} {0,1,2} {2} {3}),
    {0,1},
    (quint {0,1,2} {2} {1,3} {1,4} {0,1}),
    (quint ∅ {0} {0,1} {0,2} {0,2,3})⟩
theorem s11122m115ok : slim (adj (quint {1,2} {0,2,3,4} {0,1} {1} {1})) (quint 1 1 1 2 2) s11122m115 := by decide

def s11122m119 : Scheme 5 5 :=
  ⟨(quint (quint none (some 4) (some 1) (some 0) none) (quint (some 4) none (some 0) (some 1) (some 3)) (quint (some 1) (some 0) none none none) (quint (some 0) (some 1) none none none) (quint none (some 3) none none none)),
    (quint ∅ ∅ {2} ∅ ∅),
    (quint {0,1,4} {0,1,3,4} {0,1,2} {0,1} {3}),
    {2},
    (quint {0,1,3} {0,1,3} {2} {1,4} {0,1}),
    (quint ∅ {0} {0,1} {0,1} {0,1,3})⟩
theorem s11122m119ok : slim (adj (quint {1,2,3} {0,2,3,4} {0,1} {0,1} {1})) (quint 1 1 1 2 2) s11122m119 := by decide

def s11122m123 : Scheme 5 4 :=
  ⟨(quint (quint none (some 3) (some 2) none (some 1)) (quint (some 3) none (some 1) (some 2) (some 0)) (quint (some 2) (some 1) none none none) (quint none (some 2) none none none) (quint (some 1) (some 0) none none none)),
    (quint ∅ ∅ {0} ∅ ∅),
    (quint {1,2,3} {0,1,2,3} {0,1,2} {2} {0,1}),
    {0},
    (quad {1,4} {0,1,4} {1,3} {0,1}),
    (quad ∅ {0} {0,1} {0,1,2})⟩
theorem s11122m123ok : slim (adj (quint {1,2,4} {0,2,3,4} {0,1} {1} {0,1})) (quint 1 1 1 2 2) s11122m123 := by decide

def s11122m126 : Scheme 5 4 :=
  ⟨(quint (quint none none (some 2) (some 1) (some 0)) (quint none none (some 1) (some 0) (some 2)) (quint (some 2) (some 1) none none none) (quint (some 1) (some 0) none none none) (quint (some 0) (some 2) none none none)),
    (quint ∅ ∅ {3} ∅ ∅),
    (quint {0,1,2} {0,1,2} {1,2,3} {0,1} {0,2}),
    {3},
    (quad {1,3,4} {1,3} {1,4} {2}),
    (quad ∅ {0} {0,1} {1,2})⟩
theorem s11122m126ok : slim (adj (quint {2,3,4} {2,3,4} {0,1} {0,1} {0,1})) (quint 1 1 1 2 2) s11122m126 := by decide

def s11122m127 : Scheme 5 5 :=
  ⟨(quint (quint none none (some 1) (some 0) (some 4)) (quint none none (some 0) (some 3) (some 1)) (quint (some 1) (some 0) none none none) (quint (some 0) (some 3) none none none) (quint (some 4) (some 1) none none none)),
    (quint ∅ ∅ {2} ∅ ∅),
    (quint {0,1,4} {0,1,3} {0,1,2} {0,3} {1,4}),
    {2},
    (quint {0,1,3} {0,1,4} {2} {1,3} {0,4}),
    (quint ∅ {0} {0,1} {0,1} {0,1})⟩
theorem s11122m127ok : slim (adj (quint {1,2,3,4} {0,2,3,4} {0,1} {0,1} {0,1})) (quint 1 1 1 2 2) s11122m127 := by decide

def s11122m147 : Scheme 5 3 :=
  ⟨(quint (quint none (some 2) (some 1) none none) (quint (some 2) none (some 0) none none) (quint (some 1) (some 0) none (some 2) none) (quint none none (some 2) none none) (quint none none none none none)),
    (quint {0} {1} ∅ ∅ {1}),
    (quint {0,1,2} {0,1,2} {0,1,2} {2} {1}),
    {0,1},
    (fun i => if i = 0 then {0,1,2} else if i = 1 then {4} else {2,3}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else {0,1})⟩
theorem s11122m147ok : slim (adj (quint {1,2} {0,2} {0,1,3} {2} ∅)) (quint 1 1 1 2 2) s11122m147 := by decide

def s11122m149 : Scheme 5 3 :=
  ⟨(quint (quint none (some 1) none (some 2) none) (quint (some 1) none (some 2) none none) (quint none (some 2) none (some 0) none) (quint (some 2) none (some 0) none none) (quint none none none none none)),
    (quint {0} {0} {1} ∅ {1}),
    (quint {0,1,2} {0,1,2} {0,1,2} {0,2} {1}),
    {0,1},
    (fun i => if i = 0 then {2,3} else if i = 1 then {4} else {2,3}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else {0,1})⟩
theorem s11122m149ok : slim (adj (quint {1,3} {0,2} {1,3} {0,2} ∅)) (quint 1 1 1 2 2) s11122m149 := by decide

def s11122m151 : Scheme 5 5 :=
  ⟨(quint (quint none (some 1) (some 4) (some 0) none) (quint (some 1) none (some 0) none none) (quint (some 4) (some 0) none (some 1) none) (quint (some 0) none (some 1) none none) (quint none none none none none)),
    (quint ∅ {2} ∅ ∅ {3}),
    (quint {0,1,4} {0,1,2} {0,1,4} {0,1} {3}),
    {2,3},
    (quint {0,2,3} {0,2,3} {1} {4} {0,2}),
    (quint ∅ {0} {0,1} {2} {0,1})⟩
theorem s11122m151ok : slim (adj (quint {1,2,3} {0,2} {0,1,3} {0,2} ∅)) (quint 1 1 1 2 2) s11122m151 := by decide

def s11122m155 : Scheme 5 3 :=
  ⟨(quint (quint none (some 2) (some 0) none (some 1)) (quint (some 2) none (some 1) none none) (quint (some 0) (some 1) none (some 2) none) (quint none none (some 2) none none) (quint (some 1) none none none none)),
    (quint ∅ {0} ∅ ∅ ∅),
    (quint {0,1,2} {0,1,2} {0,1,2} {2} {1}),
    {0},
    (fun i => if i = 0 then {0,1,2} else if i = 1 then {0,4} else {2,3}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else {0,1})⟩
theorem s11122m155ok : slim (adj (quint {1,2,4} {0,2} {0,1,3} {2} {0})) (quint 1 1 1 2 2) s11122m155 := by decide

def s11122m159 : Scheme 5 5 :=
  ⟨(quint (quint none (some 1) (some 4) (some 0) (some 3)) (quint (some 1) none (some 0) none none) (quint (some 4) (some 0) none (some 1) none) (quint (some 0) none (some 1) none none) (quint (some 3) none none none none)),
    (quint ∅ {2} ∅ ∅ ∅),
    (quint {0,1,3,4} {0,1,2} {0,1,4} {0,1} {3}),
    {2},
    (quint {0,2,3} {0,2,3} {1} {0,4} {0,2}),
    (quint ∅ {0} {0,1} {0,1} {0,1,3})⟩
theorem s11122m159ok : slim (adj (quint {1,2,3,4} {0,2} {0,1,3} {0,2} {0})) (quint 1 1 1 2 2) s11122m159 := by decide

end Job
end EFL13M33Three.Outside.Regular.Leaf.Table

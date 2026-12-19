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

def s11122m383 : Scheme 5 6 :=
  ⟨(quint (quint none none (some 5) (some 4) (some 0)) (quint none none (some 0) (some 3) (some 2)) (quint (some 5) (some 0) none none (some 1)) (quint (some 4) (some 3) none none none) (quint (some 0) (some 2) (some 1) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,4,5} {0,2,3} {0,1,5} {3,4} {0,1,2}),
    ∅,
    (fun i => if i = 0 then {0,1,2,4} else if i = 1 then {2,4} else if i = 2 then {1,4} else if i = 3 then {1,3} else if i = 4 then {0,3} else {0,2}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,2} else if i = 4 then {0,3} else {0,1,4})⟩
theorem s11122m383ok : slim (adj (quint {1,2,3,4} {0,2,3,4} {0,1,4} {0,1} {0,1,2})) (quint 1 1 1 2 2) s11122m383 := by decide

def s11122m403 : Scheme 5 5 :=
  ⟨(quint (quint none (some 2) (some 4) none none) (quint (some 2) none (some 0) none none) (quint (some 4) (some 0) none (some 2) (some 3)) (quint none none (some 2) none none) (quint none none (some 3) none none)),
    (quint {0} {1} ∅ ∅ ∅),
    (quint {0,2,4} {0,1,2} {0,2,3,4} {2} {3}),
    {0,1},
    (quint {0,1,2} {1} {2,3} {2,4} {0,2}),
    (quint ∅ {0} {0,1} {0,2} {0,2,3})⟩
theorem s11122m403ok : slim (adj (quint {1,2} {0,2} {0,1,3,4} {2} {2})) (quint 1 1 1 2 2) s11122m403 := by decide

def s11122m407 : Scheme 5 5 :=
  ⟨(quint (quint none (some 1) (some 4) (some 0) none) (quint (some 1) none (some 0) none none) (quint (some 4) (some 0) none (some 1) (some 3)) (quint (some 0) none (some 1) none none) (quint none none (some 3) none none)),
    (quint ∅ {2} ∅ ∅ ∅),
    (quint {0,1,4} {0,1,2} {0,1,3,4} {0,1} {3}),
    {2},
    (quint {0,2,3} {0,2,3} {1} {2,4} {0,2}),
    (quint ∅ {0} {0,1} {0,1} {0,1,3})⟩
theorem s11122m407ok : slim (adj (quint {1,2,3} {0,2} {0,1,3,4} {0,2} {2})) (quint 1 1 1 2 2) s11122m407 := by decide

def s11122m411 : Scheme 5 4 :=
  ⟨(quint (quint none (some 2) (some 3) none (some 1)) (quint (some 2) none (some 1) none none) (quint (some 3) (some 1) none (some 2) (some 0)) (quint none none (some 2) none none) (quint (some 1) none (some 0) none none)),
    (quint ∅ {0} ∅ ∅ ∅),
    (quint {1,2,3} {0,1,2} {0,1,2,3} {2} {0,1}),
    {0},
    (quad {2,4} {0,2,4} {2,3} {0,2}),
    (quad ∅ {0} {0,1} {0,1,2})⟩
theorem s11122m411ok : slim (adj (quint {1,2,4} {0,2} {0,1,3,4} {2} {0,2})) (quint 1 1 1 2 2) s11122m411 := by decide

def s11122m413 : Scheme 5 4 :=
  ⟨(quint (quint none (some 2) none (some 1) (some 0)) (quint (some 2) none (some 1) none none) (quint none (some 1) none (some 0) (some 2)) (quint (some 1) none (some 0) none none) (quint (some 0) none (some 2) none none)),
    (quint ∅ {3} ∅ ∅ ∅),
    (quint {0,1,2} {1,2,3} {0,1,2} {0,1} {0,2}),
    {3},
    (quad {2,3,4} {2,3} {2,4} {1}),
    (quad ∅ {0} {0,1} {1,2})⟩
theorem s11122m413ok : slim (adj (quint {1,3,4} {0,2} {1,3,4} {0,2} {0,2})) (quint 1 1 1 2 2) s11122m413 := by decide

def s11122m415 : Scheme 5 5 :=
  ⟨(quint (quint none (some 1) none (some 0) (some 4)) (quint (some 1) none (some 0) none none) (quint none (some 0) none (some 3) (some 1)) (quint (some 0) none (some 3) none none) (quint (some 4) none (some 1) none none)),
    (quint ∅ {2} ∅ ∅ ∅),
    (quint {0,1,4} {0,1,2} {0,1,3} {0,3} {1,4}),
    {2},
    (quint {0,2,3} {0,2,4} {1} {2,3} {0,4}),
    (quint ∅ {0} {0,1} {0,1} {0,1})⟩
theorem s11122m415ok : slim (adj (quint {1,2,3,4} {0,2} {0,1,3,4} {0,2} {0,2})) (quint 1 1 1 2 2) s11122m415 := by decide

def s11122m435 : Scheme 5 5 :=
  ⟨(quint (quint none (some 1) (some 0) none none) (quint (some 1) none (some 4) (some 0) none) (quint (some 0) (some 4) none (some 1) (some 3)) (quint none (some 0) (some 1) none none) (quint none none (some 3) none none)),
    (quint {2} ∅ ∅ ∅ ∅),
    (quint {0,1,2} {0,1,4} {0,1,3,4} {0,1} {3}),
    {2},
    (quint {1,2,3} {1,2,3} {0} {2,4} {1,2}),
    (quint ∅ {0} {0,1} {0,1} {0,1,3})⟩
theorem s11122m435ok : slim (adj (quint {1,2} {0,2,3} {0,1,3,4} {1,2} {2})) (quint 1 1 1 2 2) s11122m435 := by decide

def s11122m438 : Scheme 5 4 :=
  ⟨(quint (quint none none (some 1) (some 0) none) (quint none none (some 0) (some 1) none) (quint (some 1) (some 0) none none (some 3)) (quint (some 0) (some 1) none none none) (quint none none (some 3) none none)),
    (quint {2} {2} ∅ ∅ ∅),
    (quint {0,1,2} {0,1,2} {0,1,3} {0,1} {3}),
    {2},
    (quad {1,2,3} {1,2,3} {1} {2,4}),
    (quad ∅ {0} {0,1} {0,1})⟩
theorem s11122m438ok : slim (adj (quint {2,3} {2,3} {0,1,3,4} {0,1,2} {2})) (quint 1 1 1 2 2) s11122m438 := by decide

def s11122m439 : Scheme 5 6 :=
  ⟨(quint (quint none (some 5) (some 4) (some 0) none) (quint (some 5) none (some 0) (some 3) none) (quint (some 4) (some 0) none (some 2) (some 1)) (quint (some 0) (some 3) (some 2) none none) (quint none none (some 1) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,4,5} {0,3,5} {0,1,2,4} {0,2,3} {1}),
    ∅,
    (fun i => if i = 0 then {0,1,2,3} else if i = 1 then {2,4} else if i = 2 then {2,3} else if i = 3 then {1,3} else if i = 4 then {0,2} else {0,1}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,2} else if i = 4 then {0,1,2} else {0,3,4})⟩
theorem s11122m439ok : slim (adj (quint {1,2,3} {0,2,3} {0,1,3,4} {0,1,2} {2})) (quint 1 1 1 2 2) s11122m439 := by decide

def s11122m443 : Scheme 5 5 :=
  ⟨(quint (quint none (some 1) (some 4) none (some 0)) (quint (some 1) none (some 0) (some 3) none) (quint (some 4) (some 0) none (some 1) (some 2)) (quint none (some 3) (some 1) none none) (quint (some 0) none (some 2) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,1,4} {0,1,3} {0,1,2,4} {1,3} {0,2}),
    ∅,
    (quint {0,2,4} {1,2,3} {2,4} {1,3} {0,2}),
    (quint ∅ {0} {0,1} {0,1} {0,1,2})⟩
theorem s11122m443ok : slim (adj (quint {1,2,4} {0,2,3} {0,1,3,4} {1,2} {0,2})) (quint 1 1 1 2 2) s11122m443 := by decide

def s11122m445 : Scheme 5 5 :=
  ⟨(quint (quint none (some 4) none (some 1) (some 0)) (quint (some 4) none (some 1) (some 3) none) (quint none (some 1) none (some 0) (some 2)) (quint (some 1) (some 3) (some 0) none none) (quint (some 0) none (some 2) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,1,4} {1,3,4} {0,1,2} {0,1,3} {0,2}),
    ∅,
    (quint {2,3,4} {1,2,3} {2,4} {1,3} {0,1}),
    (quint ∅ {0} {0,1} {0,1} {0,1,3})⟩
theorem s11122m445ok : slim (adj (quint {1,3,4} {0,2,3} {1,3,4} {0,1,2} {0,2})) (quint 1 1 1 2 2) s11122m445 := by decide

def s11122m447 : Scheme 5 6 :=
  ⟨(quint (quint none (some 5) none (some 0) (some 4)) (quint (some 5) none (some 0) (some 3) none) (quint none (some 0) none (some 2) (some 1)) (quint (some 0) (some 3) (some 2) none none) (quint (some 4) none (some 1) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,4,5} {0,3,5} {0,1,2} {0,2,3} {1,4}),
    ∅,
    (fun i => if i = 0 then {0,1,2,3} else if i = 1 then {2,4} else if i = 2 then {2,3} else if i = 3 then {1,3} else if i = 4 then {0,4} else {0,1}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,2} else if i = 4 then {0,1} else {0,3,4})⟩
theorem s11122m447ok : slim (adj (quint {1,2,3,4} {0,2,3} {0,1,3,4} {0,1,2} {0,2})) (quint 1 1 1 2 2) s11122m447 := by decide

end Job
end EFL13M33Three.Outside.Regular.Leaf.Table

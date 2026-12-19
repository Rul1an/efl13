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

def s11122m467 : Scheme 5 4 :=
  ⟨(quint (quint none (some 2) (some 1) none none) (quint (some 2) none (some 3) none (some 1)) (quint (some 1) (some 3) none (some 2) (some 0)) (quint none none (some 2) none none) (quint none (some 1) (some 0) none none)),
    (quint {0} ∅ ∅ ∅ ∅),
    (quint {0,1,2} {1,2,3} {0,1,2,3} {2} {0,1}),
    {0},
    (quad {2,4} {1,2,4} {2,3} {1,2}),
    (quad ∅ {0} {0,1} {0,1,2})⟩
theorem s11122m467ok : slim (adj (quint {1,2} {0,2,4} {0,1,3,4} {2} {1,2})) (quint 1 1 1 2 2) s11122m467 := by decide

def s11122m471 : Scheme 5 5 :=
  ⟨(quint (quint none (some 4) (some 3) (some 1) none) (quint (some 4) none (some 1) none (some 0)) (quint (some 3) (some 1) none (some 0) (some 2)) (quint (some 1) none (some 0) none none) (quint none (some 0) (some 2) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {1,3,4} {0,1,4} {0,1,2,3} {0,1} {0,2}),
    ∅,
    (quint {2,3,4} {0,2,3} {2,4} {0,2} {0,1}),
    (quint ∅ {0} {0,1} {0,1,2} {0,1,3})⟩
theorem s11122m471ok : slim (adj (quint {1,2,3} {0,2,4} {0,1,3,4} {0,2} {1,2})) (quint 1 1 1 2 2) s11122m471 := by decide

def s11122m474 : Scheme 5 4 :=
  ⟨(quint (quint none none (some 1) none (some 0)) (quint none none (some 0) none (some 1)) (quint (some 1) (some 0) none (some 3) none) (quint none none (some 3) none none) (quint (some 0) (some 1) none none none)),
    (quint {2} {2} ∅ ∅ ∅),
    (quint {0,1,2} {0,1,2} {0,1,3} {3} {0,1}),
    {2},
    (quad {1,2,4} {1,2,4} {1} {2,3}),
    (quad ∅ {0} {0,1} {0,1})⟩
theorem s11122m474ok : slim (adj (quint {2,4} {2,4} {0,1,3,4} {2} {0,1,2})) (quint 1 1 1 2 2) s11122m474 := by decide

def s11122m475 : Scheme 5 6 :=
  ⟨(quint (quint none (some 5) (some 4) none (some 0)) (quint (some 5) none (some 0) none (some 3)) (quint (some 4) (some 0) none (some 2) (some 1)) (quint none none (some 2) none none) (quint (some 0) (some 3) (some 1) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,4,5} {0,3,5} {0,1,2,4} {2} {0,1,3}),
    ∅,
    (fun i => if i = 0 then {0,1,2,4} else if i = 1 then {2,4} else if i = 2 then {2,3} else if i = 3 then {1,4} else if i = 4 then {0,2} else {0,1}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,1} else if i = 4 then {0,1,2} else {0,3,4})⟩
theorem s11122m475ok : slim (adj (quint {1,2,4} {0,2,4} {0,1,3,4} {2} {0,1,2})) (quint 1 1 1 2 2) s11122m475 := by decide

def s11122m477 : Scheme 5 5 :=
  ⟨(quint (quint none (some 4) none (some 3) (some 1)) (quint (some 4) none (some 1) none (some 0)) (quint none (some 1) none (some 0) (some 2)) (quint (some 3) none (some 0) none none) (quint (some 1) (some 0) (some 2) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {1,3,4} {0,1,4} {0,1,2} {0,3} {0,1,2}),
    ∅,
    (quint {2,3,4} {1,2,4} {2,4} {0,3} {0,1}),
    (quint ∅ {0} {0,1} {0,1} {0,1,3})⟩
theorem s11122m477ok : slim (adj (quint {1,3,4} {0,2,4} {1,3,4} {0,2} {0,1,2})) (quint 1 1 1 2 2) s11122m477 := by decide

def s11122m479 : Scheme 5 6 :=
  ⟨(quint (quint none (some 5) none (some 4) (some 0)) (quint (some 5) none (some 0) none (some 3)) (quint none (some 0) none (some 2) (some 1)) (quint (some 4) none (some 2) none none) (quint (some 0) (some 3) (some 1) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,4,5} {0,3,5} {0,1,2} {2,4} {0,1,3}),
    ∅,
    (fun i => if i = 0 then {0,1,2,4} else if i = 1 then {2,4} else if i = 2 then {2,3} else if i = 3 then {1,4} else if i = 4 then {0,3} else {0,1}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,1} else if i = 4 then {0,2} else {0,3,4})⟩
theorem s11122m479ok : slim (adj (quint {1,2,3,4} {0,2,4} {0,1,3,4} {0,2} {0,1,2})) (quint 1 1 1 2 2) s11122m479 := by decide

def s11122m483 : Scheme 5 4 :=
  ⟨(quint (quint none (some 2) (some 1) none none) (quint (some 2) none none (some 1) (some 0)) (quint (some 1) none none (some 0) (some 2)) (quint none (some 1) (some 0) none none) (quint none (some 0) (some 2) none none)),
    (quint {3} ∅ ∅ ∅ ∅),
    (quint {1,2,3} {0,1,2} {0,1,2} {0,1} {0,2}),
    {3},
    (quad {2,3,4} {2,3} {2,4} {0}),
    (quad ∅ {0} {0,1} {1,2})⟩
theorem s11122m483ok : slim (adj (quint {1,2} {0,3,4} {0,3,4} {1,2} {1,2})) (quint 1 1 1 2 2) s11122m483 := by decide

def s11122m487 : Scheme 5 5 :=
  ⟨(quint (quint none (some 4) (some 1) (some 3) none) (quint (some 4) none none (some 1) (some 0)) (quint (some 1) none none (some 0) (some 2)) (quint (some 3) (some 1) (some 0) none none) (quint none (some 0) (some 2) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {1,3,4} {0,1,4} {0,1,2} {0,1,3} {0,2}),
    ∅,
    (quint {2,3,4} {0,2,3} {2,4} {0,3} {0,1}),
    (quint ∅ {0} {0,1} {0,1} {0,1,3})⟩
theorem s11122m487ok : slim (adj (quint {1,2,3} {0,3,4} {0,3,4} {0,1,2} {1,2})) (quint 1 1 1 2 2) s11122m487 := by decide

def s11122m491 : Scheme 5 5 :=
  ⟨(quint (quint none (some 1) (some 4) none (some 0)) (quint (some 1) none none (some 0) (some 3)) (quint (some 4) none none (some 2) (some 1)) (quint none (some 0) (some 2) none none) (quint (some 0) (some 3) (some 1) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,1,4} {0,1,3} {1,2,4} {0,2} {0,1,3}),
    ∅,
    (quint {1,3,4} {0,2,4} {2,3} {1,4} {0,2}),
    (quint ∅ {0} {0,1} {0,1} {0,1,2})⟩
theorem s11122m491ok : slim (adj (quint {1,2,4} {0,3,4} {0,3,4} {1,2} {0,1,2})) (quint 1 1 1 2 2) s11122m491 := by decide

def s11122m495 : Scheme 5 5 :=
  ⟨(quint (quint none (some 4) (some 1) none (some 3)) (quint (some 4) none none (some 0) (some 1)) (quint (some 1) none none (some 2) (some 0)) (quint none (some 0) (some 2) none none) (quint (some 3) (some 1) (some 0) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {1,3,4} {0,1,4} {0,1,2} {0,2} {0,1,3}),
    ∅,
    (quint {2,3,4} {0,2,4} {2,3} {0,4} {0,1}),
    (quint ∅ {0} {0,1} {0,1} {0,1,3})⟩
theorem s11122m495ok : slim (adj (quint {1,2,3,4} {0,3,4} {0,3,4} {0,1,2} {0,1,2})) (quint 1 1 1 2 2) s11122m495 := by decide

def s11122m499 : Scheme 5 5 :=
  ⟨(quint (quint none (some 1) (some 0) none none) (quint (some 1) none none (some 0) (some 4)) (quint (some 0) none none (some 3) (some 1)) (quint none (some 0) (some 3) none none) (quint none (some 4) (some 1) none none)),
    (quint {2} ∅ ∅ ∅ ∅),
    (quint {0,1,2} {0,1,4} {0,1,3} {0,3} {1,4}),
    {2},
    (quint {1,2,3} {1,2,4} {0} {2,3} {1,4}),
    (quint ∅ {0} {0,1} {0,1} {0,1})⟩
theorem s11122m499ok : slim (adj (quint {1,2} {0,2,3,4} {0,1,3,4} {1,2} {1,2})) (quint 1 1 1 2 2) s11122m499 := by decide

def s11122m503 : Scheme 5 6 :=
  ⟨(quint (quint none (some 5) (some 0) (some 4) none) (quint (some 5) none none (some 0) (some 3)) (quint (some 0) none none (some 2) (some 1)) (quint (some 4) (some 0) (some 2) none none) (quint none (some 3) (some 1) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,4,5} {0,3,5} {0,1,2} {0,2,4} {1,3}),
    ∅,
    (fun i => if i = 0 then {0,1,2,3} else if i = 1 then {2,4} else if i = 2 then {2,3} else if i = 3 then {1,4} else if i = 4 then {0,3} else {0,1}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,1} else if i = 4 then {0,2} else {0,3,4})⟩
theorem s11122m503ok : slim (adj (quint {1,2,3} {0,2,3,4} {0,1,3,4} {0,1,2} {1,2})) (quint 1 1 1 2 2) s11122m503 := by decide

end Job
end EFL13M33Three.Outside.Regular.Leaf.Table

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

def s11122m959 : Scheme 5 6 :=
  ⟨(quint (quint none (some 5) none (some 0) (some 4)) (quint (some 5) none (some 0) (some 3) none) (quint none (some 0) none (some 2) (some 1)) (quint (some 0) (some 3) (some 2) none none) (quint (some 4) none (some 1) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,4,5} {0,3,5} {0,1,2} {0,2,3} {1,4}),
    ∅,
    (fun i => if i = 0 then {0,1,2,3} else if i = 1 then {2,4} else if i = 2 then {2,3} else if i = 3 then {1,3} else if i = 4 then {0,4} else {0,1}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,2} else if i = 4 then {0,1} else {0,3,4})⟩
theorem s11122m959ok : slim (adj (quint {1,2,3,4} {0,2,3} {0,1,3,4} {0,1,2,4} {0,2,3})) (quint 1 1 1 2 2) s11122m959 := by decide

def s11122m983 : Scheme 5 5 :=
  ⟨(quint (quint none (some 1) (some 0) (some 4) none) (quint (some 1) none (some 3) none (some 0)) (quint (some 0) (some 3) none none (some 2)) (quint (some 4) none none none (some 1)) (quint none (some 0) (some 2) (some 1) none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,1,4} {0,1,3} {0,2,3} {1,4} {0,1,2}),
    ∅,
    (quint {1,2,4} {3,4} {2,4} {1,2} {0,3}),
    (quint ∅ {0} {0,1} {0,1,2} {0,1})⟩
theorem s11122m983ok : slim (adj (quint {1,2,3} {0,2,4} {0,1,3,4} {0,2,4} {1,2,3})) (quint 1 1 1 2 2) s11122m983 := by decide

def s11122m986 : Scheme 5 6 :=
  ⟨(quint (quint none none (some 5) none (some 1)) (quint none none (some 1) none (some 2)) (quint (some 5) (some 1) none (some 4) none) (quint none none (some 4) none (some 0)) (quint (some 1) (some 2) none (some 0) none)),
    (quint {3} {3} ∅ ∅ ∅),
    (quint {1,3,5} {1,2,3} {1,4,5} {0,4} {0,1,2}),
    {3},
    (fun i => if i = 0 then {3,4} else if i = 1 then {1,2,4} else if i = 2 then {1,4} else if i = 3 then {1} else if i = 4 then {2,3} else {0,2}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {1,2} else if i = 4 then {0,1} else {1,3,4})⟩
theorem s11122m986ok : slim (adj (quint {2,4} {2,4} {0,1,3,4} {2,4} {0,1,2,3})) (quint 1 1 1 2 2) s11122m986 := by decide

def s11122m987 : Scheme 5 5 :=
  ⟨(quint (quint none (some 1) (some 4) none (some 0)) (quint (some 1) none (some 0) none (some 3)) (quint (some 4) (some 0) none (some 2) none) (quint none none (some 2) none (some 1)) (quint (some 0) (some 3) none (some 1) none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,1,4} {0,1,3} {0,2,4} {1,2} {0,1,3}),
    ∅,
    (quint {0,1,2,4} {3,4} {2,3} {1,4} {0,2}),
    (quint ∅ {0} {0,1} {0,1} {0,1,2})⟩
theorem s11122m987ok : slim (adj (quint {1,2,4} {0,2,4} {0,1,3,4} {2,4} {0,1,2,3})) (quint 1 1 1 2 2) s11122m987 := by decide

def s11122m989 : Scheme 5 5 :=
  ⟨(quint (quint none (some 4) none (some 3) (some 1)) (quint (some 4) none (some 1) none (some 0)) (quint none (some 1) none (some 0) (some 2)) (quint (some 3) none (some 0) none none) (quint (some 1) (some 0) (some 2) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {1,3,4} {0,1,4} {0,1,2} {0,3} {0,1,2}),
    ∅,
    (quint {2,3,4} {1,2,4} {2,4} {0,3} {0,1}),
    (quint ∅ {0} {0,1} {0,1} {0,1,3})⟩
theorem s11122m989ok : slim (adj (quint {1,3,4} {0,2,4} {1,3,4} {0,2,4} {0,1,2,3})) (quint 1 1 1 2 2) s11122m989 := by decide

def s11122m991 : Scheme 5 6 :=
  ⟨(quint (quint none (some 5) none (some 4) (some 0)) (quint (some 5) none (some 0) none (some 3)) (quint none (some 0) none (some 2) (some 1)) (quint (some 4) none (some 2) none none) (quint (some 0) (some 3) (some 1) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,4,5} {0,3,5} {0,1,2} {2,4} {0,1,3}),
    ∅,
    (fun i => if i = 0 then {0,1,2,4} else if i = 1 then {2,4} else if i = 2 then {2,3} else if i = 3 then {1,4} else if i = 4 then {0,3} else {0,1}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,1} else if i = 4 then {0,2} else {0,3,4})⟩
theorem s11122m991ok : slim (adj (quint {1,2,3,4} {0,2,4} {0,1,3,4} {0,2,4} {0,1,2,3})) (quint 1 1 1 2 2) s11122m991 := by decide

def s11122m999 : Scheme 5 5 :=
  ⟨(quint (quint none (some 4) (some 1) (some 3) none) (quint (some 4) none none (some 1) (some 0)) (quint (some 1) none none (some 0) (some 2)) (quint (some 3) (some 1) (some 0) none none) (quint none (some 0) (some 2) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {1,3,4} {0,1,4} {0,1,2} {0,1,3} {0,2}),
    ∅,
    (quint {2,3,4} {0,2,3} {2,4} {0,3} {0,1}),
    (quint ∅ {0} {0,1} {0,1} {0,1,3})⟩
theorem s11122m999ok : slim (adj (quint {1,2,3} {0,3,4} {0,3,4} {0,1,2,4} {1,2,3})) (quint 1 1 1 2 2) s11122m999 := by decide

def s11122m1003 : Scheme 5 5 :=
  ⟨(quint (quint none (some 1) (some 4) none (some 0)) (quint (some 1) none none (some 0) (some 3)) (quint (some 4) none none (some 2) (some 1)) (quint none (some 0) (some 2) none none) (quint (some 0) (some 3) (some 1) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,1,4} {0,1,3} {1,2,4} {0,2} {0,1,3}),
    ∅,
    (quint {1,3,4} {0,2,4} {2,3} {1,4} {0,2}),
    (quint ∅ {0} {0,1} {0,1} {0,1,2})⟩
theorem s11122m1003ok : slim (adj (quint {1,2,4} {0,3,4} {0,3,4} {1,2,4} {0,1,2,3})) (quint 1 1 1 2 2) s11122m1003 := by decide

def s11122m1007 : Scheme 5 5 :=
  ⟨(quint (quint none (some 4) (some 1) none (some 3)) (quint (some 4) none none (some 0) (some 1)) (quint (some 1) none none (some 2) (some 0)) (quint none (some 0) (some 2) none none) (quint (some 3) (some 1) (some 0) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {1,3,4} {0,1,4} {0,1,2} {0,2} {0,1,3}),
    ∅,
    (quint {2,3,4} {0,2,4} {2,3} {0,4} {0,1}),
    (quint ∅ {0} {0,1} {0,1} {0,1,3})⟩
theorem s11122m1007ok : slim (adj (quint {1,2,3,4} {0,3,4} {0,3,4} {0,1,2,4} {0,1,2,3})) (quint 1 1 1 2 2) s11122m1007 := by decide

def s11122m1015 : Scheme 5 6 :=
  ⟨(quint (quint none (some 5) (some 0) (some 4) none) (quint (some 5) none none (some 0) (some 3)) (quint (some 0) none none (some 2) (some 1)) (quint (some 4) (some 0) (some 2) none none) (quint none (some 3) (some 1) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,4,5} {0,3,5} {0,1,2} {0,2,4} {1,3}),
    ∅,
    (fun i => if i = 0 then {0,1,2,3} else if i = 1 then {2,4} else if i = 2 then {2,3} else if i = 3 then {1,4} else if i = 4 then {0,3} else {0,1}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,1} else if i = 4 then {0,2} else {0,3,4})⟩
theorem s11122m1015ok : slim (adj (quint {1,2,3} {0,2,3,4} {0,1,3,4} {0,1,2,4} {1,2,3})) (quint 1 1 1 2 2) s11122m1015 := by decide

def s11122m1019 : Scheme 5 6 :=
  ⟨(quint (quint none (some 5) (some 4) none (some 0)) (quint (some 5) none none (some 0) (some 3)) (quint (some 4) none none (some 2) (some 1)) (quint none (some 0) (some 2) none none) (quint (some 0) (some 3) (some 1) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,4,5} {0,3,5} {1,2,4} {0,2} {0,1,3}),
    ∅,
    (fun i => if i = 0 then {1,3,4} else if i = 1 then {2,4} else if i = 2 then {2,3} else if i = 3 then {1,4} else if i = 4 then {0,2} else {0,1}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,1} else if i = 4 then {0,1,2} else {0,3,4})⟩
theorem s11122m1019ok : slim (adj (quint {1,2,4} {0,2,3,4} {0,1,3,4} {1,2,4} {0,1,2,3})) (quint 1 1 1 2 2) s11122m1019 := by decide

def s11122m1021 : Scheme 5 5 :=
  ⟨(quint (quint none (some 4) none (some 0) (some 1)) (quint (some 4) none (some 1) none (some 3)) (quint none (some 1) none (some 2) (some 0)) (quint (some 0) none (some 2) none none) (quint (some 1) (some 3) (some 0) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,1,4} {1,3,4} {0,1,2} {0,2} {0,1,3}),
    ∅,
    (quint {2,3,4} {1,2,4} {2,3} {1,4} {0,1}),
    (quint ∅ {0} {0,1} {0,1} {0,1,3})⟩
theorem s11122m1021ok : slim (adj (quint {1,3,4} {0,2,3,4} {1,3,4} {0,1,2,4} {0,1,2,3})) (quint 1 1 1 2 2) s11122m1021 := by decide

end Job
end EFL13M33Three.Outside.Regular.Leaf.Table

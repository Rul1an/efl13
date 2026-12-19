module
public import EFL13.M33Three.LeafTableJobTrial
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

def s1112m51 : Scheme 4 3 :=
  ⟨(quad (quad none (some 1) (some 2) none) (quad (some 1) none none (some 2)) (quad (some 2) none none (some 0)) (quad none (some 2) (some 0) none)),
    (quad {0} {0} {1} ∅),
    (quad {0,1,2} {0,1,2} {0,1,2} {0,2}),
    {0,1},
    (fun i => if i = 0 then {2,3} else if i = 1 then {0,2} else {2,3}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else {0,1})⟩
theorem s1112m51ok : test (adj (quad {1,2} {0,3} {0,3} {1,2})) (quad 1 1 1 2) s1112m51 := by decide

def s1112m55 : Scheme 4 4 :=
  ⟨(quad (quad none (some 1) (some 0) (some 3)) (quad (some 1) none none (some 0)) (quad (some 0) none none (some 1)) (quad (some 3) (some 0) (some 1) none)),
    (quad ∅ {2} {2} ∅),
    (quad {0,1,3} {0,1,2} {0,1,2} {0,1,3}),
    {2},
    (quad {0,2,3} {0,2,3} {2} {0,3}),
    (quad ∅ {0} {0,1} {0,1})⟩
theorem s1112m55ok : test (adj (quad {1,2,3} {0,3} {0,3} {0,1,2})) (quad 1 1 1 2) s1112m55 := by decide

def s1112m59 : Scheme 4 4 :=
  ⟨(quad (quad none (some 1) (some 0) none) (quad (some 1) none (some 3) (some 0)) (quad (some 0) (some 3) none (some 1)) (quad none (some 0) (some 1) none)),
    (quad {2} ∅ ∅ ∅),
    (quad {0,1,2} {0,1,3} {0,1,3} {0,1}),
    {2},
    (quad {1,2,3} {1,2,3} {0} {1,2}),
    (quad ∅ {0} {0,1} {0,1})⟩
theorem s1112m59ok : test (adj (quad {1,2} {0,2,3} {0,1,3} {1,2})) (quad 1 1 1 2) s1112m59 := by decide

def s1112m61 : Scheme 4 4 :=
  ⟨(quad (quad none (some 1) none (some 0)) (quad (some 1) none (some 0) (some 3)) (quad none (some 0) none (some 1)) (quad (some 0) (some 3) (some 1) none)),
    (quad {2} ∅ {2} ∅),
    (quad {0,1,2} {0,1,3} {0,1,2} {0,1,3}),
    {2},
    (quad {1,2,3} {1,2,3} {2} {1,3}),
    (quad ∅ {0} {0,1} {0,1})⟩
theorem s1112m61ok : test (adj (quad {1,3} {0,2,3} {1,3} {0,1,2})) (quad 1 1 1 2) s1112m61 := by decide

def s1112m62 : Scheme 4 4 :=
  ⟨(quad (quad none none (some 1) (some 0)) (quad none none (some 0) (some 1)) (quad (some 1) (some 0) none (some 3)) (quad (some 0) (some 1) (some 3) none)),
    (quad {2} {2} ∅ ∅),
    (quad {0,1,2} {0,1,2} {0,1,3} {0,1,3}),
    {2},
    (quad {1,2,3} {1,2,3} {1} {2,3}),
    (quad ∅ {0} {0,1} {0,1})⟩
theorem s1112m62ok : test (adj (quad {2,3} {2,3} {0,1,3} {0,1,2})) (quad 1 1 1 2) s1112m62 := by decide

def s1112m63 : Scheme 4 5 :=
  ⟨(quad (quad none (some 4) (some 3) (some 0)) (quad (some 4) none (some 0) (some 2)) (quad (some 3) (some 0) none (some 1)) (quad (some 0) (some 2) (some 1) none)),
    (quad ∅ ∅ ∅ ∅),
    (quad {0,3,4} {0,2,4} {0,1,3} {0,1,2}),
    ∅,
    (fun i => if i = 0 then {0,1,2,3} else if i = 1 then {2,3} else if i = 2 then {1,3} else if i = 3 then {0,2} else {0,1}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,1} else {0,2,3})⟩
theorem s1112m63ok : test (adj (quad {1,2,3} {0,2,3} {0,1,3} {0,1,2})) (quad 1 1 1 2) s1112m63 := by decide

end Job
end EFL13M33Three.Outside.Regular.Leaf.Table

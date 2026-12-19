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

def s1112m27 : Scheme 4 4 :=
  ⟨(quad (quad none (some 3) (some 2) none) (quad (some 3) none (some 0) (some 2)) (quad (some 2) (some 0) none none) (quad none (some 2) none none)),
    (quad {0} ∅ {1} ∅),
    (quad {0,2,3} {0,2,3} {0,1,2} {2}),
    {0,1},
    (quad {0,1,2} {2} {1,3} {0,1}),
    (quad ∅ {0} {0,1} {0,2})⟩
theorem s1112m27ok : test (adj (quad {1,2} {0,2,3} {0,1} {1})) (quad 1 1 1 2) s1112m27 := by decide

def s1112m30 : Scheme 4 3 :=
  ⟨(quad (quad none none (some 1) (some 2)) (quad none none (some 2) (some 0)) (quad (some 1) (some 2) none none) (quad (some 2) (some 0) none none)),
    (quad {0} {1} {0} ∅),
    (quad {0,1,2} {0,1,2} {0,1,2} {0,2}),
    {0,1},
    (fun i => if i = 0 then {1,3} else if i = 1 then {1,2} else {1,3}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else {0,1})⟩
theorem s1112m30ok : test (adj (quad {2,3} {2,3} {0,1} {0,1})) (quad 1 1 1 2) s1112m30 := by decide

def s1112m31 : Scheme 4 4 :=
  ⟨(quad (quad none (some 3) (some 1) (some 0)) (quad (some 3) none (some 0) (some 1)) (quad (some 1) (some 0) none none) (quad (some 0) (some 1) none none)),
    (quad ∅ ∅ {2} ∅),
    (quad {0,1,3} {0,1,3} {0,1,2} {0,1}),
    {2},
    (quad {0,1,3} {0,1,3} {2} {0,1}),
    (quad ∅ {0} {0,1} {0,1})⟩
theorem s1112m31ok : test (adj (quad {1,2,3} {0,2,3} {0,1} {0,1})) (quad 1 1 1 2) s1112m31 := by decide

def s1112m42 : Scheme 4 4 :=
  ⟨(quad (quad none none (some 3) none) (quad none none (some 1) none) (quad (some 3) (some 1) none (some 0)) (quad none none (some 0) none)),
    (quad {0,1} {0,2} ∅ ∅),
    (quad {0,1,3} {0,1,2} {0,1,3} {0}),
    {0,1,2},
    (quad {2,3} {1,2} {1} {0,2}),
    (quad ∅ {0} {0,1} {0,1})⟩
theorem s1112m42ok : test (adj (quad {2} {2} {0,1,3} {2})) (quad 1 1 1 2) s1112m42 := by decide

def s1112m43 : Scheme 4 4 :=
  ⟨(quad (quad none (some 2) (some 3) none) (quad (some 2) none (some 0) none) (quad (some 3) (some 0) none (some 2)) (quad none none (some 2) none)),
    (quad {0} {1} ∅ ∅),
    (quad {0,2,3} {0,1,2} {0,2,3} {2}),
    {0,1},
    (quad {0,1,2} {1} {2,3} {0,2}),
    (quad ∅ {0} {0,1} {0,2})⟩
theorem s1112m43ok : test (adj (quad {1,2} {0,2} {0,1,3} {2})) (quad 1 1 1 2) s1112m43 := by decide

def s1112m45 : Scheme 4 3 :=
  ⟨(quad (quad none (some 1) none (some 2)) (quad (some 1) none (some 2) none) (quad none (some 2) none (some 0)) (quad (some 2) none (some 0) none)),
    (quad {0} {0} {1} ∅),
    (quad {0,1,2} {0,1,2} {0,1,2} {0,2}),
    {0,1},
    (fun i => if i = 0 then {2,3} else if i = 1 then {1,2} else {2,3}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else {0,1})⟩
theorem s1112m45ok : test (adj (quad {1,3} {0,2} {1,3} {0,2})) (quad 1 1 1 2) s1112m45 := by decide

def s1112m47 : Scheme 4 4 :=
  ⟨(quad (quad none (some 1) (some 3) (some 0)) (quad (some 1) none (some 0) none) (quad (some 3) (some 0) none (some 1)) (quad (some 0) none (some 1) none)),
    (quad ∅ {2} ∅ ∅),
    (quad {0,1,3} {0,1,2} {0,1,3} {0,1}),
    {2},
    (quad {0,2,3} {0,2,3} {1} {0,2}),
    (quad ∅ {0} {0,1} {0,1})⟩
theorem s1112m47ok : test (adj (quad {1,2,3} {0,2} {0,1,3} {0,2})) (quad 1 1 1 2) s1112m47 := by decide

end Job
end EFL13M33Three.Outside.Regular.Leaf.Table

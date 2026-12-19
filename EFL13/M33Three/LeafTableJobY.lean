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

def s0112m15 : Scheme 4 5 :=
  ⟨(quad (quad none (some 4) (some 1) (some 3)) (quad (some 4) none (some 3) none) (quad (some 1) (some 3) none none) (quad (some 3) none none none)),
    (quad {0,2} {1} {2} ∅),
    (quad {0,1,2,3,4} {1,3,4} {1,2,3} {3}),
    {0,1,2},
    (fun i => if i = 0 then {0} else if i = 1 then {0,1,2} else if i = 2 then {0,2} else if i = 3 then {0,3} else {0,1}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,1,2} else {0,1,2,3})⟩
theorem s0112m15ok : test (adj (quad {1,2,3} {0,2} {0,1} {0})) (quad 0 1 1 2) s0112m15 := by decide

def s0112m31 : Scheme 4 5 :=
  ⟨(quad (quad none (some 4) (some 2) (some 1)) (quad (some 4) none (some 1) (some 2)) (quad (some 2) (some 1) none none) (quad (some 1) (some 2) none none)),
    (quad {0,3} ∅ {0} ∅),
    (quad {0,1,2,3,4} {1,2,4} {0,1,2} {1,2}),
    {0,3},
    (fun i => if i = 0 then {0,2} else if i = 1 then {0,1,3} else if i = 2 then {0,1,3} else if i = 3 then {0} else {0,1}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,1,2} else {0,1,2,3})⟩
theorem s0112m31ok : test (adj (quad {1,2,3} {0,2,3} {0,1} {0,1})) (quad 0 1 1 2) s0112m31 := by decide

def s0112m47 : Scheme 4 5 :=
  ⟨(quad (quad none (some 2) (some 4) (some 1)) (quad (some 2) none (some 1) none) (quad (some 4) (some 1) none (some 2)) (quad (some 1) none (some 2) none)),
    (quad {0,3} {0} ∅ ∅),
    (quad {0,1,2,3,4} {0,1,2} {1,2,4} {1,2}),
    {0,3},
    (fun i => if i = 0 then {0,1} else if i = 1 then {0,2,3} else if i = 2 then {0,2,3} else if i = 3 then {0} else {0,2}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,1,2} else {0,1,2,3})⟩
theorem s0112m47ok : test (adj (quad {1,2,3} {0,2} {0,1,3} {0,2})) (quad 0 1 1 2) s0112m47 := by decide

def s0112m55 : Scheme 4 5 :=
  ⟨(quad (quad none (some 4) (some 2) (some 3)) (quad (some 4) none none (some 2)) (quad (some 2) none none (some 0)) (quad (some 3) (some 2) (some 0) none)),
    (quad {0,1} {0} {1} ∅),
    (quad {0,1,2,3,4} {0,2,4} {0,1,2} {0,2,3}),
    {0,1},
    (fun i => if i = 0 then {0,2,3} else if i = 1 then {0,2} else if i = 2 then {0,2,3} else if i = 3 then {0,3} else {0,1}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,1,2} else {0,1,2,3})⟩
theorem s0112m55ok : test (adj (quad {1,2,3} {0,3} {0,3} {0,1,2})) (quad 0 1 1 2) s0112m55 := by decide

def s0112m63 : Scheme 4 6 :=
  ⟨(quad (quad none (some 5) (some 1) (some 0)) (quad (some 5) none (some 0) (some 1)) (quad (some 1) (some 0) none (some 4)) (quad (some 0) (some 1) (some 4) none)),
    (quad {2,3} ∅ ∅ ∅),
    (quad {0,1,2,3,5} {0,1,5} {0,1,4} {0,1,4}),
    {2,3},
    (fun i => if i = 0 then {0,1,2,3} else if i = 1 then {0,1,2,3} else if i = 2 then {0} else if i = 3 then {0} else if i = 4 then {2,3} else {0,1}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,1,2} else if i = 4 then {0,1} else {0,1,2,3})⟩
theorem s0112m63ok : test (adj (quad {1,2,3} {0,2,3} {0,1,3} {0,1,2})) (quad 0 1 1 2) s0112m63 := by decide

end Job
end EFL13M33Three.Outside.Regular.Leaf.Table

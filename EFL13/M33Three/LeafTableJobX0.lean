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

def s1112m3 : Scheme 4 4 :=
  ⟨(quad (quad none (some 3) (some 1) none) (quad (some 3) none none none) (quad (some 1) none none none) (quad none none none none)),
    (quad {0} {1,2} {0,2} {1}),
    (quad {0,1,3} {1,2,3} {0,1,2} {1}),
    {0,1,2},
    (quad {0,2} {3} {2} {0,1}),
    (quad ∅ {0} {0,1} {0,1,2})⟩
theorem s1112m3ok : test (adj (quad {1,2} {0} {0} ∅)) (quad 1 1 1 2) s1112m3 := by decide

def s1112m7 : Scheme 4 4 :=
  ⟨(quad (quad none (some 3) (some 1) (some 0)) (quad (some 3) none none none) (quad (some 1) none none none) (quad (some 0) none none none)),
    (quad ∅ {0,1} {0,2} ∅),
    (quad {0,1,3} {0,1,3} {0,1,2} {0}),
    {0,1,2},
    (quad {0,3} {0,2} {2} {0,1}),
    (quad ∅ {0} {0,1} {0,1})⟩
theorem s1112m7ok : test (adj (quad {1,2,3} {0} {0} {0})) (quad 1 1 1 2) s1112m7 := by decide

def s1112m9 : Scheme 4 4 :=
  ⟨(quad (quad none (some 3) none none) (quad (some 3) none (some 1) none) (quad none (some 1) none none) (quad none none none none)),
    (quad {1,2} {0} {0,2} {1}),
    (quad {1,2,3} {0,1,3} {0,1,2} {1}),
    {0,1,2},
    (quad {1,2} {3} {2} {0,1}),
    (quad ∅ {0} {0,1} {0,1,2})⟩
theorem s1112m9ok : test (adj (quad {1} {0,2} {1} ∅)) (quad 1 1 1 2) s1112m9 := by decide

def s1112m10 : Scheme 4 4 :=
  ⟨(quad (quad none none (some 3) none) (quad none none (some 1) none) (quad (some 3) (some 1) none none) (quad none none none none)),
    (quad {1,2} {0,2} {0} {1}),
    (quad {1,2,3} {0,1,2} {0,1,3} {1}),
    {0,1,2},
    (quad {1,2} {3} {1} {0,2}),
    (quad ∅ {0} {0,1} {0,1,2})⟩
theorem s1112m10ok : test (adj (quad {2} {2} {0,1} ∅)) (quad 1 1 1 2) s1112m10 := by decide

def s1112m11 : Scheme 4 4 :=
  ⟨(quad (quad none (some 3) (some 1) none) (quad (some 3) none (some 0) none) (quad (some 1) (some 0) none none) (quad none none none none)),
    (quad {0} {1} {2} {1}),
    (quad {0,1,3} {0,1,3} {0,1,2} {1}),
    {0,1,2},
    (quad {0,1,2} {3} {2} {0,1}),
    (quad ∅ {0} {0,1} {0,1})⟩
theorem s1112m11ok : test (adj (quad {1,2} {0,2} {0,1} ∅)) (quad 1 1 1 2) s1112m11 := by decide

def s1112m15 : Scheme 4 4 :=
  ⟨(quad (quad none (some 3) (some 0) (some 2)) (quad (some 3) none (some 2) none) (quad (some 0) (some 2) none none) (quad (some 2) none none none)),
    (quad ∅ {0} {1} ∅),
    (quad {0,2,3} {0,2,3} {0,1,2} {2}),
    {0,1},
    (quad {0,1,2} {2} {0,3} {0,1}),
    (quad ∅ {0} {0,1} {0,2})⟩
theorem s1112m15ok : test (adj (quad {1,2,3} {0,2} {0,1} {0})) (quad 1 1 1 2) s1112m15 := by decide

def s1112m25 : Scheme 4 4 :=
  ⟨(quad (quad none (some 3) none none) (quad (some 3) none (some 1) (some 0)) (quad none (some 1) none none) (quad none (some 0) none none)),
    (quad {0,1} ∅ {0,2} ∅),
    (quad {0,1,3} {0,1,3} {0,1,2} {0}),
    {0,1,2},
    (quad {1,3} {1,2} {2} {0,1}),
    (quad ∅ {0} {0,1} {0,1})⟩
theorem s1112m25ok : test (adj (quad {1} {0,2,3} {1} {1})) (quad 1 1 1 2) s1112m25 := by decide

end Job
end EFL13M33Three.Outside.Regular.Leaf.Table

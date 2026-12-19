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

def s11122m281 : Scheme 5 3 :=
  ⟨(quint (quint none (some 1) none none (some 2)) (quint (some 1) none (some 2) none none) (quint none (some 2) none none (some 0)) (quint none none none none none) (quint (some 2) none (some 0) none none)),
    (quint {0} {0} {1} {1} ∅),
    (quint {0,1,2} {0,1,2} {0,1,2} {1} {0,2}),
    {0,1},
    (fun i => if i = 0 then {2,4} else if i = 1 then {3} else {2,4}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else {0,1})⟩
theorem s11122m281ok : slim (adj (quint {1,4} {0,2} {1,4} ∅ {0,2})) (quint 1 1 1 2 2) s11122m281 := by decide

def s11122m283 : Scheme 5 5 :=
  ⟨(quint (quint none (some 1) (some 4) none (some 0)) (quint (some 1) none (some 0) none none) (quint (some 4) (some 0) none none (some 1)) (quint none none none none none) (quint (some 0) none (some 1) none none)),
    (quint ∅ {2} ∅ {3} ∅),
    (quint {0,1,4} {0,1,2} {0,1,4} {3} {0,1}),
    {2,3},
    (quint {0,2,4} {0,2,4} {1} {3} {0,2}),
    (quint ∅ {0} {0,1} {2} {0,1})⟩
theorem s11122m283ok : slim (adj (quint {1,2,4} {0,2} {0,1,4} ∅ {0,2})) (quint 1 1 1 2 2) s11122m283 := by decide

def s11122m287 : Scheme 5 4 :=
  ⟨(quint (quint none (some 1) (some 3) (some 2) (some 0)) (quint (some 1) none (some 2) none none) (quint (some 3) (some 2) none none (some 1)) (quint (some 2) none none none none) (quint (some 0) none (some 1) none none)),
    (quint ∅ {0} ∅ ∅ ∅),
    (quint {0,1,2,3} {0,1,2} {1,2,3} {2} {0,1}),
    {0},
    (quad {0,4} {0,2,4} {0,3} {0,2}),
    (quad ∅ {0} {0,1} {0,1,2})⟩
theorem s11122m287ok : slim (adj (quint {1,2,3,4} {0,2} {0,1,4} {0} {0,2})) (quint 1 1 1 2 2) s11122m287 := by decide

def s11122m307 : Scheme 5 3 :=
  ⟨(quint (quint none (some 2) (some 1) none none) (quint (some 2) none (some 0) (some 1) none) (quint (some 1) (some 0) none none (some 2)) (quint none (some 1) none none none) (quint none none (some 2) none none)),
    (quint {0} ∅ ∅ ∅ ∅),
    (quint {0,1,2} {0,1,2} {0,1,2} {1} {2}),
    {0},
    (fun i => if i = 0 then {0,1,2} else if i = 1 then {1,3} else {2,4}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else {0,1})⟩
theorem s11122m307ok : slim (adj (quint {1,2} {0,2,3} {0,1,4} {1} {2})) (quint 1 1 1 2 2) s11122m307 := by decide

def s11122m310 : Scheme 5 3 :=
  ⟨(quint (quint none none (some 2) (some 1) none) (quint none none (some 1) (some 2) none) (quint (some 2) (some 1) none none (some 0)) (quint (some 1) (some 2) none none none) (quint none none (some 0) none none)),
    (quint {0} {0} ∅ ∅ ∅),
    (quint {0,1,2} {0,1,2} {0,1,2} {1,2} {0}),
    {0},
    (fun i => if i = 0 then {2,4} else if i = 1 then {1,3} else {1,3}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else {0,1})⟩
theorem s11122m310ok : slim (adj (quint {2,3} {2,3} {0,1,4} {0,1} {2})) (quint 1 1 1 2 2) s11122m310 := by decide

def s11122m311 : Scheme 5 3 :=
  ⟨(quint (quint none (some 2) (some 1) (some 0) none) (quint (some 2) none (some 0) (some 1) none) (quint (some 1) (some 0) none none (some 2)) (quint (some 0) (some 1) none none none) (quint none none (some 2) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,1,2} {0,1,2} {0,1,2} {0,1} {2}),
    ∅,
    (fun i => if i = 0 then {0,1,3} else if i = 1 then {0,1,3} else {2,4}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else {0,1})⟩
theorem s11122m311ok : slim (adj (quint {1,2,3} {0,2,3} {0,1,4} {0,1} {2})) (quint 1 1 1 2 2) s11122m311 := by decide

def s11122m313 : Scheme 5 3 :=
  ⟨(quint (quint none (some 2) none none (some 1)) (quint (some 2) none (some 1) (some 0) none) (quint none (some 1) none none (some 2)) (quint none (some 0) none none none) (quint (some 1) none (some 2) none none)),
    (quint {0} ∅ {0} ∅ ∅),
    (quint {0,1,2} {0,1,2} {0,1,2} {0} {1,2}),
    {0},
    (fun i => if i = 0 then {1,3} else if i = 1 then {2,4} else {2,4}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else {0,1})⟩
theorem s11122m313ok : slim (adj (quint {1,4} {0,2,3} {1,4} {1} {0,2})) (quint 1 1 1 2 2) s11122m313 := by decide

def s11122m315 : Scheme 5 3 :=
  ⟨(quint (quint none (some 1) (some 2) none (some 0)) (quint (some 1) none (some 0) (some 2) none) (quint (some 2) (some 0) none none (some 1)) (quint none (some 2) none none none) (quint (some 0) none (some 1) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,1,2} {0,1,2} {0,1,2} {2} {0,1}),
    ∅,
    (fun i => if i = 0 then {0,2,4} else if i = 1 then {0,2,4} else {1,3}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else {0,1})⟩
theorem s11122m315ok : slim (adj (quint {1,2,4} {0,2,3} {0,1,4} {1} {0,2})) (quint 1 1 1 2 2) s11122m315 := by decide

def s11122m319 : Scheme 5 5 :=
  ⟨(quint (quint none (some 4) (some 3) (some 1) (some 0)) (quint (some 4) none (some 1) (some 0) none) (quint (some 3) (some 1) none none (some 2)) (quint (some 1) (some 0) none none none) (quint (some 0) none (some 2) none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,1,3,4} {0,1,4} {1,2,3} {0,1} {0,2}),
    ∅,
    (quint {0,3,4} {0,1,3} {2,4} {0,2} {0,1}),
    (quint ∅ {0} {0,1} {0,1,2} {0,1,3})⟩
theorem s11122m319ok : slim (adj (quint {1,2,3,4} {0,2,3} {0,1,4} {0,1} {0,2})) (quint 1 1 1 2 2) s11122m319 := by decide

def s11122m323 : Scheme 5 3 :=
  ⟨(quint (quint none (some 1) (some 2) none none) (quint (some 1) none none none (some 2)) (quint (some 2) none none none (some 0)) (quint none none none none none) (quint none (some 2) (some 0) none none)),
    (quint {0} {0} {1} {1} ∅),
    (quint {0,1,2} {0,1,2} {0,1,2} {1} {0,2}),
    {0,1},
    (fun i => if i = 0 then {2,4} else if i = 1 then {3} else {2,4}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else {0,1})⟩
theorem s11122m323ok : slim (adj (quint {1,2} {0,4} {0,4} ∅ {1,2})) (quint 1 1 1 2 2) s11122m323 := by decide

def s11122m327 : Scheme 5 3 :=
  ⟨(quint (quint none (some 2) (some 1) (some 0) none) (quint (some 2) none none none (some 1)) (quint (some 1) none none none (some 2)) (quint (some 0) none none none none) (quint none (some 1) (some 2) none none)),
    (quint ∅ {0} {0} ∅ ∅),
    (quint {0,1,2} {0,1,2} {0,1,2} {0} {1,2}),
    {0},
    (fun i => if i = 0 then {0,3} else if i = 1 then {2,4} else {2,4}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else {0,1})⟩
theorem s11122m327ok : slim (adj (quint {1,2,3} {0,4} {0,4} {0} {1,2})) (quint 1 1 1 2 2) s11122m327 := by decide

def s11122m331 : Scheme 5 5 :=
  ⟨(quint (quint none (some 1) (some 0) none (some 4)) (quint (some 1) none none none (some 0)) (quint (some 0) none none none (some 1)) (quint none none none none none) (quint (some 4) (some 0) (some 1) none none)),
    (quint ∅ {2} {2} {3} ∅),
    (quint {0,1,4} {0,1,2} {0,1,2} {3} {0,1,4}),
    {2,3},
    (quint {0,2,4} {0,2,4} {2} {3} {0,4}),
    (quint ∅ {0} {0,1} {2} {0,1})⟩
theorem s11122m331ok : slim (adj (quint {1,2,4} {0,4} {0,4} ∅ {0,1,2})) (quint 1 1 1 2 2) s11122m331 := by decide

end Job
end EFL13M33Three.Outside.Regular.Leaf.Table

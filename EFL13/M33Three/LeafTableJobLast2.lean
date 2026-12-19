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

def s11122m163 : Scheme 5 3 :=
  ⟨(quint (quint none (some 1) (some 2) none none) (quint (some 1) none none (some 2) none) (quint (some 2) none none (some 0) none) (quint none (some 2) (some 0) none none) (quint none none none none none)),
    (quint {0} {0} {1} ∅ {1}),
    (quint {0,1,2} {0,1,2} {0,1,2} {0,2} {1}),
    {0,1},
    (fun i => if i = 0 then {2,3} else if i = 1 then {4} else {2,3}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else {0,1})⟩
theorem s11122m163ok : slim (adj (quint {1,2} {0,3} {0,3} {1,2} ∅)) (quint 1 1 1 2 2) s11122m163 := by decide

def s11122m167 : Scheme 5 5 :=
  ⟨(quint (quint none (some 1) (some 0) (some 4) none) (quint (some 1) none none (some 0) none) (quint (some 0) none none (some 1) none) (quint (some 4) (some 0) (some 1) none none) (quint none none none none none)),
    (quint ∅ {2} {2} ∅ {3}),
    (quint {0,1,4} {0,1,2} {0,1,2} {0,1,4} {3}),
    {2,3},
    (quint {0,2,3} {0,2,3} {2} {4} {0,3}),
    (quint ∅ {0} {0,1} {2} {0,1})⟩
theorem s11122m167ok : slim (adj (quint {1,2,3} {0,3} {0,3} {0,1,2} ∅)) (quint 1 1 1 2 2) s11122m167 := by decide

def s11122m171 : Scheme 5 3 :=
  ⟨(quint (quint none (some 2) (some 1) none (some 0)) (quint (some 2) none none (some 1) none) (quint (some 1) none none (some 2) none) (quint none (some 1) (some 2) none none) (quint (some 0) none none none none)),
    (quint ∅ {0} {0} ∅ ∅),
    (quint {0,1,2} {0,1,2} {0,1,2} {1,2} {0}),
    {0},
    (fun i => if i = 0 then {0,4} else if i = 1 then {2,3} else {2,3}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else {0,1})⟩
theorem s11122m171ok : slim (adj (quint {1,2,4} {0,3} {0,3} {1,2} {0})) (quint 1 1 1 2 2) s11122m171 := by decide

def s11122m175 : Scheme 5 4 :=
  ⟨(quint (quint none (some 1) (some 0) none (some 3)) (quint (some 1) none none (some 0) none) (quint (some 0) none none (some 1) none) (quint none (some 0) (some 1) none none) (quint (some 3) none none none none)),
    (quint ∅ {2} {2} ∅ ∅),
    (quint {0,1,3} {0,1,2} {0,1,2} {0,1} {3}),
    {2},
    (quad {0,2,3} {0,2,3} {2} {0,4}),
    (quad ∅ {0} {0,1} {0,1})⟩
theorem s11122m175ok : slim (adj (quint {1,2,3,4} {0,3} {0,3} {0,1,2} {0})) (quint 1 1 1 2 2) s11122m175 := by decide

def s11122m179 : Scheme 5 5 :=
  ⟨(quint (quint none (some 1) (some 0) none none) (quint (some 1) none (some 4) (some 0) none) (quint (some 0) (some 4) none (some 1) none) (quint none (some 0) (some 1) none none) (quint none none none none none)),
    (quint {2} ∅ ∅ ∅ {3}),
    (quint {0,1,2} {0,1,4} {0,1,4} {0,1} {3}),
    {2,3},
    (quint {1,2,3} {1,2,3} {0} {4} {1,2}),
    (quint ∅ {0} {0,1} {2} {0,1})⟩
theorem s11122m179ok : slim (adj (quint {1,2} {0,2,3} {0,1,3} {1,2} ∅)) (quint 1 1 1 2 2) s11122m179 := by decide

def s11122m181 : Scheme 5 5 :=
  ⟨(quint (quint none (some 1) none (some 0) none) (quint (some 1) none (some 0) (some 4) none) (quint none (some 0) none (some 1) none) (quint (some 0) (some 4) (some 1) none none) (quint none none none none none)),
    (quint {2} ∅ {2} ∅ {3}),
    (quint {0,1,2} {0,1,4} {0,1,2} {0,1,4} {3}),
    {2,3},
    (quint {1,2,3} {1,2,3} {2} {4} {1,3}),
    (quint ∅ {0} {0,1} {2} {0,1})⟩
theorem s11122m181ok : slim (adj (quint {1,3} {0,2,3} {1,3} {0,1,2} ∅)) (quint 1 1 1 2 2) s11122m181 := by decide

def s11122m182 : Scheme 5 5 :=
  ⟨(quint (quint none none (some 1) (some 0) none) (quint none none (some 0) (some 1) none) (quint (some 1) (some 0) none (some 4) none) (quint (some 0) (some 1) (some 4) none none) (quint none none none none none)),
    (quint {2} {2} ∅ ∅ {3}),
    (quint {0,1,2} {0,1,2} {0,1,4} {0,1,4} {3}),
    {2,3},
    (quint {1,2,3} {1,2,3} {1} {4} {2,3}),
    (quint ∅ {0} {0,1} {2} {0,1})⟩
theorem s11122m182ok : slim (adj (quint {2,3} {2,3} {0,1,3} {0,1,2} ∅)) (quint 1 1 1 2 2) s11122m182 := by decide

def s11122m183 : Scheme 5 5 :=
  ⟨(quint (quint none (some 1) (some 4) (some 0) none) (quint (some 1) none (some 0) (some 2) none) (quint (some 4) (some 0) none (some 3) none) (quint (some 0) (some 2) (some 3) none none) (quint none none none none none)),
    (quint ∅ ∅ ∅ ∅ {1}),
    (quint {0,1,4} {0,1,2} {0,3,4} {0,2,3} {1}),
    {1},
    (quint {0,1,2,3} {4} {1,3} {2,3} {0,2}),
    (quint ∅ {0} {0,1} {0,2} {0,1,3})⟩
theorem s11122m183ok : slim (adj (quint {1,2,3} {0,2,3} {0,1,3} {0,1,2} ∅)) (quint 1 1 1 2 2) s11122m183 := by decide

def s11122m187 : Scheme 5 3 :=
  ⟨(quint (quint none (some 1) (some 0) none (some 2)) (quint (some 1) none (some 2) (some 0) none) (quint (some 0) (some 2) none (some 1) none) (quint none (some 0) (some 1) none none) (quint (some 2) none none none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,1,2} {0,1,2} {0,1,2} {0,1} {2}),
    ∅,
    (fun i => if i = 0 then {1,2,3} else if i = 1 then {1,2,3} else {0,4}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else {0,1})⟩
theorem s11122m187ok : slim (adj (quint {1,2,4} {0,2,3} {0,1,3} {1,2} {0})) (quint 1 1 1 2 2) s11122m187 := by decide

def s11122m191 : Scheme 5 6 :=
  ⟨(quint (quint none (some 4) (some 0) (some 2) (some 3)) (quint (some 4) none (some 5) (some 0) none) (quint (some 0) (some 5) none (some 1) none) (quint (some 2) (some 0) (some 1) none none) (quint (some 3) none none none none)),
    (quint ∅ ∅ ∅ ∅ ∅),
    (quint {0,2,3,4} {0,4,5} {0,1,5} {0,1,2} {3}),
    ∅,
    (fun i => if i = 0 then {0,1,2,3} else if i = 1 then {2,3} else if i = 2 then {0,3} else if i = 3 then {0,4} else if i = 4 then {0,1} else {1,2}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,2} else if i = 4 then {0,2,3} else {0,1,4})⟩
theorem s11122m191ok : slim (adj (quint {1,2,3,4} {0,2,3} {0,1,3} {0,1,2} {0})) (quint 1 1 1 2 2) s11122m191 := by decide

def s11122m211 : Scheme 5 3 :=
  ⟨(quint (quint none (some 2) (some 1) none none) (quint (some 2) none (some 0) none (some 1)) (quint (some 1) (some 0) none (some 2) none) (quint none none (some 2) none none) (quint none (some 1) none none none)),
    (quint {0} ∅ ∅ ∅ ∅),
    (quint {0,1,2} {0,1,2} {0,1,2} {2} {1}),
    {0},
    (fun i => if i = 0 then {0,1,2} else if i = 1 then {1,4} else {2,3}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else {0,1})⟩
theorem s11122m211ok : slim (adj (quint {1,2} {0,2,4} {0,1,3} {2} {1})) (quint 1 1 1 2 2) s11122m211 := by decide

def s11122m213 : Scheme 5 3 :=
  ⟨(quint (quint none (some 2) none (some 1) none) (quint (some 2) none (some 1) none (some 0)) (quint none (some 1) none (some 2) none) (quint (some 1) none (some 2) none none) (quint none (some 0) none none none)),
    (quint {0} ∅ {0} ∅ ∅),
    (quint {0,1,2} {0,1,2} {0,1,2} {1,2} {0}),
    {0},
    (fun i => if i = 0 then {1,4} else if i = 1 then {2,3} else {2,3}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else {0,1})⟩
theorem s11122m213ok : slim (adj (quint {1,3} {0,2,4} {1,3} {0,2} {1})) (quint 1 1 1 2 2) s11122m213 := by decide

end Job
end EFL13M33Three.Outside.Regular.Leaf.Table

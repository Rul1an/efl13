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

def s01222m559 : Scheme 5 6 :=
  ⟨(quint (quint none (some 5) (some 2) (some 3) (some 1)) (quint (some 5) none none (some 1) none) (quint (some 2) none none none none) (quint (some 3) (some 1) none none (some 0)) (quint (some 1) none none (some 0) none)),
    (quint {4} {2} ∅ ∅ ∅),
    (quint {1,2,3,4,5} {1,2,5} {2} {0,1,3} {0,1}),
    {2,4},
    (fun i => if i = 0 then {3,4} else if i = 1 then {0,3,4} else if i = 2 then {0,2} else if i = 3 then {0,3} else if i = 4 then {0} else {0,1}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {1} else if i = 3 then {0,1,2} else if i = 4 then {1,2,3} else {1,2,3,4})⟩
theorem s01222m559ok : slim (adj (quint {1,2,3,4} {0,3} {0} {0,1,4} {0,3})) (quint 0 1 2 2 2) s01222m559 := by decide

def s01222m575 : Scheme 5 7 :=
  ⟨(quint (quint none (some 5) (some 0) (some 3) (some 2)) (quint (some 5) none (some 6) (some 0) none) (quint (some 0) (some 6) none none none) (quint (some 3) (some 0) none none (some 1)) (quint (some 2) none none (some 1) none)),
    (quint {4} ∅ ∅ ∅ ∅),
    (quint {0,2,3,4,5} {0,5,6} {0,6} {0,1,3} {1,2}),
    {4},
    (fun i => if i = 0 then {0,1,2,3} else if i = 1 then {3,4} else if i = 2 then {0,4} else if i = 3 then {0,3} else if i = 4 then {0} else if i = 5 then {0,1} else {1,2}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,1,2} else if i = 4 then {0,2,3} else if i = 5 then {0,2,3,4} else {0,5})⟩
theorem s01222m575ok : slim (adj (quint {1,2,3,4} {0,2,3} {0,1} {0,1,4} {0,3})) (quint 0 1 2 2 2) s01222m575 := by decide

def s01222m591 : Scheme 5 6 :=
  ⟨(quint (quint none (some 5) (some 2) (some 1) (some 3)) (quint (some 5) none none none (some 1)) (quint (some 2) none none none none) (quint (some 1) none none none (some 0)) (quint (some 3) (some 1) none (some 0) none)),
    (quint {4} {2} ∅ ∅ ∅),
    (quint {1,2,3,4,5} {1,2,5} {2} {0,1} {0,1,3}),
    {2,4},
    (fun i => if i = 0 then {3,4} else if i = 1 then {0,3,4} else if i = 2 then {0,2} else if i = 3 then {0,4} else if i = 4 then {0} else {0,1}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {1} else if i = 3 then {0,1,2} else if i = 4 then {1,2,3} else {1,2,3,4})⟩
theorem s01222m591ok : slim (adj (quint {1,2,3,4} {0,4} {0} {0,4} {0,1,3})) (quint 0 1 2 2 2) s01222m591 := by decide

def s01222m607 : Scheme 5 7 :=
  ⟨(quint (quint none (some 5) (some 0) (some 3) (some 2)) (quint (some 5) none (some 6) none (some 0)) (quint (some 0) (some 6) none none none) (quint (some 3) none none none (some 1)) (quint (some 2) (some 0) none (some 1) none)),
    (quint {4} ∅ ∅ ∅ ∅),
    (quint {0,2,3,4,5} {0,5,6} {0,6} {1,3} {0,1,2}),
    {4},
    (fun i => if i = 0 then {0,1,2,4} else if i = 1 then {3,4} else if i = 2 then {0,4} else if i = 3 then {0,3} else if i = 4 then {0} else if i = 5 then {0,1} else {1,2}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,1,2} else if i = 4 then {0,2,3} else if i = 5 then {0,2,3,4} else {0,5})⟩
theorem s01222m607ok : slim (adj (quint {1,2,3,4} {0,2,4} {0,1} {0,4} {0,1,3})) (quint 0 1 2 2 2) s01222m607 := by decide

def s01222m623 : Scheme 5 5 :=
  ⟨(quint (quint none (some 4) (some 1) (some 0) (some 3)) (quint (some 4) none none (some 1) (some 0)) (quint (some 1) none none none none) (quint (some 0) (some 1) none none none) (quint (some 3) (some 0) none none none)),
    (quint {2} ∅ ∅ ∅ ∅),
    (quint {0,1,2,3,4} {0,1,4} {1} {0,1} {0,3}),
    {2},
    (quint {0,1,3,4} {0,2,3} {0} {0,4} {0,1}),
    (quint ∅ {0} {0,1} {0,1,2} {0,1,2,3})⟩
theorem s01222m623ok : slim (adj (quint {1,2,3,4} {0,3,4} {0} {0,1,4} {0,1,3})) (quint 0 1 2 2 2) s01222m623 := by decide

def s01222m639 : Scheme 5 7 :=
  ⟨(quint (quint none (some 5) (some 0) (some 3) (some 2)) (quint (some 5) none (some 6) none (some 0)) (quint (some 0) (some 6) none none none) (quint (some 3) none none none (some 1)) (quint (some 2) (some 0) none (some 1) none)),
    (quint {4} ∅ ∅ ∅ ∅),
    (quint {0,2,3,4,5} {0,5,6} {0,6} {1,3} {0,1,2}),
    {4},
    (fun i => if i = 0 then {0,1,2,4} else if i = 1 then {3,4} else if i = 2 then {0,4} else if i = 3 then {0,3} else if i = 4 then {0} else if i = 5 then {0,1} else {1,2}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,1,2} else if i = 4 then {0,2,3} else if i = 5 then {0,2,3,4} else {0,5})⟩
theorem s01222m639ok : slim (adj (quint {1,2,3,4} {0,2,3,4} {0,1} {0,1,4} {0,1,3})) (quint 0 1 2 2 2) s01222m639 := by decide

def s01222m687 : Scheme 5 6 :=
  ⟨(quint (quint none (some 5) (some 2) (some 3) (some 1)) (quint (some 5) none none (some 1) none) (quint (some 2) none none none none) (quint (some 3) (some 1) none none (some 0)) (quint (some 1) none none (some 0) none)),
    (quint {4} {2} ∅ ∅ ∅),
    (quint {1,2,3,4,5} {1,2,5} {2} {0,1,3} {0,1}),
    {2,4},
    (fun i => if i = 0 then {3,4} else if i = 1 then {0,3,4} else if i = 2 then {0,2} else if i = 3 then {0,3} else if i = 4 then {0} else {0,1}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {1} else if i = 3 then {0,1,2} else if i = 4 then {1,2,3} else {1,2,3,4})⟩
theorem s01222m687ok : slim (adj (quint {1,2,3,4} {0,3} {0,3} {0,1,2,4} {0,3})) (quint 0 1 2 2 2) s01222m687 := by decide

def s01222m703 : Scheme 5 7 :=
  ⟨(quint (quint none (some 5) (some 0) (some 3) (some 2)) (quint (some 5) none (some 6) (some 0) none) (quint (some 0) (some 6) none none none) (quint (some 3) (some 0) none none (some 1)) (quint (some 2) none none (some 1) none)),
    (quint {4} ∅ ∅ ∅ ∅),
    (quint {0,2,3,4,5} {0,5,6} {0,6} {0,1,3} {1,2}),
    {4},
    (fun i => if i = 0 then {0,1,2,3} else if i = 1 then {3,4} else if i = 2 then {0,4} else if i = 3 then {0,3} else if i = 4 then {0} else if i = 5 then {0,1} else {1,2}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,1,2} else if i = 4 then {0,2,3} else if i = 5 then {0,2,3,4} else {0,5})⟩
theorem s01222m703ok : slim (adj (quint {1,2,3,4} {0,2,3} {0,1,3} {0,1,2,4} {0,3})) (quint 0 1 2 2 2) s01222m703 := by decide

end Job
end EFL13M33Three.Outside.Regular.Leaf.Table

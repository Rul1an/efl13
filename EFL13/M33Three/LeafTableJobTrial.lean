module
public import EFL13.M33Three.LeafTableJobSound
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

def adj (L : Fin n → Finset (Fin n)) (x y : Fin n) := y ∈ L x
instance {L : Fin n → Finset (Fin n)} : DecidableRel (adj L) := fun _ _ => by unfold adj; infer_instance

def s0112m7 : Scheme 4 5 :=
  ⟨(quad (quad none (some 4) (some 2) (some 1)) (quad (some 4) none none none) (quad (some 2) none none none) (quad (some 1) none none none)),
    (quad {0,3} {1,2} {0,1} ∅),
    (quad {0,1,2,3,4} {1,2,4} {0,1,2} {1}),
    {0,1,2,3},
    (fun i => if i = 0 then {0,2} else if i = 1 then {0,3} else if i = 2 then {0,2} else if i = 3 then {0} else {0,1}),
    (fun i => if i = 0 then ∅ else if i = 1 then {0} else if i = 2 then {0,1} else if i = 3 then {0,1,2} else {0,1,2,3})⟩
theorem s0112m7ok : test (adj (quad {1,2,3} {0} {0} {0})) (quad 0 1 1 2) s0112m7 := by decide


end Job
end Table
end EFL13M33Three.Outside.Regular.Leaf

module
public import EFL13.M33Three.LeafFourDone
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}

/-- Any eligible graph works with either menu of matchings. Vertices 1 through 4
have triple degree two. If a pair is held back, the leaf must keep three
other internal neighbours and its low-degree companions must each keep one. -/
theorem fiveChoices (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Prop)
    (leaf : (e01 ∧ (e02 ∨ e03 ∨ e04)) ∨ (e02 ∧ (e03 ∨ e04)) ∨ (e03 ∧ e04))
    (other : e12 ∨ e13 ∨ e14 ∨ e23 ∨ e24 ∨ e34) :
    let a01 := e01 → (e02 ∧ e03 ∧ e04) ∧ (e12 ∨ e13 ∨ e14)
    let a02 := e02 → (e01 ∧ e03 ∧ e04) ∧ (e12 ∨ e23 ∨ e24)
    let a03 := e03 → (e01 ∧ e02 ∧ e04) ∧ (e13 ∨ e23 ∨ e34)
    let a04 := e04 → (e01 ∧ e02 ∧ e03) ∧ (e14 ∨ e24 ∨ e34)
    let a12 := e12 → (e01 ∨ e13 ∨ e14) ∧ (e02 ∨ e23 ∨ e24)
    let a13 := e13 → (e01 ∨ e12 ∨ e14) ∧ (e03 ∨ e23 ∨ e34)
    let a14 := e14 → (e01 ∨ e12 ∨ e13) ∧ (e04 ∨ e24 ∨ e34)
    let a23 := e23 → (e02 ∨ e12 ∨ e24) ∧ (e03 ∨ e13 ∨ e34)
    let a24 := e24 → (e02 ∨ e12 ∨ e23) ∧ (e04 ∨ e14 ∨ e34)
    let a34 := e34 → (e03 ∨ e13 ∨ e23) ∧ (e04 ∨ e14 ∨ e24)
    ((a12 ∧ a34) ∨ (a13 ∧ a24) ∨ (a14 ∧ a23)) ∧
    ((a01 ∧ a23) ∨ (a01 ∧ a24) ∨ (a02 ∧ a13) ∨ (a03 ∧ a14) ∨ (a04 ∧ a12)) := by
  grind only
end EFL13M33Three.Outside.Regular.Leaf

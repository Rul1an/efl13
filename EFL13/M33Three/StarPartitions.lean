module
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section

namespace EFLStarPartitions

/-- Blocks may be the edges of a matching, the unmatched points, and the distinguished pivot.
Counts of block kinds and counts of vertex colours within each kind determine the orbit. -/
theorem iso {V V' B B' K C : Type} [Fintype V] [Fintype V'] [Fintype B] [Fintype B']
    [DecidableEq B] [DecidableEq B'] [DecidableEq K] [DecidableEq C]
    (part : V → B) (part' : V' → B') (kind : B → K) (kind' : B' → K)
    (col : V → C) (col' : V' → C)
    (counts : ∀ k, Fintype.card {b // kind b = k} = Fintype.card {d // kind' d = k})
    (inside : ∀ b d, kind b = kind' d → ∀ c,
      Fintype.card {x : {x // part x = b} // col x.val = c} =
      Fintype.card {y : {y // part' y = d} // col' y.val = c}) :
    ∃ (blocks : B ≃ B') (points : V ≃ V'),
      (∀ b, kind' (blocks b) = kind b) ∧ (∀ x, part' (points x) = blocks (part x)) ∧
      (∀ x, col' (points x) = col x) := by
  classical
  let byKind (k : K) := Fintype.equivOfCardEq (counts k)
  let blocks := Equiv.ofFiberEquiv byKind
  have hb (b : B) : kind' (blocks b) = kind b := Equiv.ofFiberEquiv_map byKind b
  let inner (b : B) (c : C) := Fintype.equivOfCardEq (inside b (blocks b) (hb b).symm c)
  let localMap (b : B) := Equiv.ofFiberEquiv (inner b)
  let alternate (y : V') := blocks.symm (part' y)
  let adjust (b : B) : {y // part' y = blocks b} ≃ {y // alternate y = b} :=
    Equiv.subtypeEquivRight fun y => by
      change part' y = blocks b ↔ blocks.symm (part' y) = b
      constructor
      · intro h
        rw [h, blocks.symm_apply_apply]
      · intro h
        simpa using congrArg blocks h
  let maps (b : B) := (localMap b).trans (adjust b)
  let points := Equiv.ofFiberEquiv maps
  refine ⟨blocks,points,hb,?_,?_⟩
  · intro x
    have h : blocks.symm (part' (points x)) = part x := Equiv.ofFiberEquiv_map maps x
    simpa using congrArg blocks h
  · intro x
    exact Equiv.ofFiberEquiv_map (inner (part x)) ⟨x,rfl⟩

end EFLStarPartitions

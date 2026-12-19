module
public import EFL13.M33Three.LeafFiveCover
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf.Five
open EFL13Geometry EFL13Completion EFLFan Finset EFL13M33Three.Outside.Regular.Walk
abbrev I := Fin 5
abbrev Matrix5 := I → I → Option C

def tab {α : Type} (a b d e f : α) (i : I) : α :=
  if i = 0 then a else if i = 1 then b else if i = 2 then d else if i = 3 then e else f

def checkRow (b : Duo) (r : I → Option C) : Prop :=
  ∀ j : I, r j ≠ some b.1 ∧ r j ≠ some b.2 ∧
    ∀ k : I, r j = r k → r j ≠ none → j = k

instance (b : Duo) (r : I → Option C) : Decidable (checkRow b r) := by
  unfold checkRow
  infer_instance

abbrev vacant (a b d e i j : I) :=
  i = j ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a) ∨ (i = d ∧ j = e) ∨ (i = e ∧ j = d)

def check (x y u v : Duo) (a b d e : I) (t : Matrix5) : Prop :=
  (∀ i : I, checkRow (tab (0,0) x y u v i) (t i)) ∧
  ∀ i j : I, t i j = t j i ∧ (t i j = none ↔ vacant a b d e i j)

instance (x y u v : Duo) (a b d e : I) (t : Matrix5) : Decidable (check x y u v a b d e t) := by
  unfold check vacant
  infer_instance

def menu (x y u v : Duo) : Prop :=
  let has := fun a b d e => ∃ t, check x y u v a b d e t
  x.1 ≠ x.2 ∧ y.1 ≠ y.2 ∧ u.1 ≠ u.2 ∧ v.1 ≠ v.2 ∧
  ((has 1 2 3 4 ∧ has 1 3 2 4 ∧ has 1 4 2 3) ∨
   (has 0 1 2 3 ∧ has 0 1 2 4 ∧ has 0 2 1 3 ∧ has 0 3 1 4 ∧ has 0 4 1 2))


theorem ws01010101 : menu (0,1) (0,1) (0,1) (0,1) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 2) (some 3) (some 4) (some 5))
      (tab (some 2) none none (some 3) (some 4))
      (tab (some 3) none none (some 5) (some 2))
      (tab (some 4) (some 3) (some 5) none none)
      (tab (some 5) (some 4) (some 2) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 3) (some 4) (some 5))
      (tab (some 2) none (some 4) none (some 3))
      (tab (some 3) (some 4) none (some 5) none)
      (tab (some 4) none (some 5) none (some 2))
      (tab (some 5) (some 3) none (some 2) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 3) (some 4) (some 5))
      (tab (some 2) none (some 4) (some 5) none)
      (tab (some 3) (some 4) none none (some 2))
      (tab (some 4) (some 5) none none (some 3))
      (tab (some 5) none (some 2) (some 3) none), by decide⟩⟩⟩

theorem ws01010102 : menu (0,1) (0,1) (0,1) (0,2) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 2) (some 3) (some 4) (some 1))
      (tab (some 2) none none (some 5) (some 3))
      (tab (some 3) none none (some 2) (some 4))
      (tab (some 4) (some 5) (some 2) none none)
      (tab (some 1) (some 3) (some 4) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 4) (some 3) (some 1))
      (tab (some 2) none (some 5) none (some 3))
      (tab (some 4) (some 5) none (some 2) none)
      (tab (some 3) none (some 2) none (some 4))
      (tab (some 1) (some 3) none (some 4) none), by decide⟩,
    ⟨tab (tab none (some 4) (some 2) (some 3) (some 1))
      (tab (some 4) none (some 5) (some 2) none)
      (tab (some 2) (some 5) none none (some 3))
      (tab (some 3) (some 2) none none (some 4))
      (tab (some 1) none (some 3) (some 4) none), by decide⟩⟩⟩

theorem ws01010112 : menu (0,1) (0,1) (0,1) (1,2) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 2) (some 4) (some 5) (some 3))
      (tab (some 2) none none (some 3) (some 4))
      (tab (some 4) none none (some 2) (some 5))
      (tab (some 5) (some 3) (some 2) none none)
      (tab (some 3) (some 4) (some 5) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 5) (some 4) (some 3))
      (tab (some 2) none (some 3) none (some 4))
      (tab (some 5) (some 3) none (some 2) none)
      (tab (some 4) none (some 2) none (some 5))
      (tab (some 3) (some 4) none (some 5) none), by decide⟩,
    ⟨tab (tab none (some 5) (some 2) (some 4) (some 3))
      (tab (some 5) none (some 3) (some 2) none)
      (tab (some 2) (some 3) none none (some 4))
      (tab (some 4) (some 2) none none (some 5))
      (tab (some 3) none (some 4) (some 5) none), by decide⟩⟩⟩

theorem ws01010123 : menu (0,1) (0,1) (0,1) (2,3) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 2) (some 3) (some 4) (some 1))
      (tab (some 2) none none (some 3) (some 4))
      (tab (some 3) none none (some 2) (some 5))
      (tab (some 4) (some 3) (some 2) none none)
      (tab (some 1) (some 4) (some 5) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 4) (some 3) (some 1))
      (tab (some 2) none (some 3) none (some 4))
      (tab (some 4) (some 3) none (some 2) none)
      (tab (some 3) none (some 2) none (some 5))
      (tab (some 1) (some 4) none (some 5) none), by decide⟩,
    ⟨tab (tab none (some 4) (some 2) (some 3) (some 1))
      (tab (some 4) none (some 3) (some 2) none)
      (tab (some 2) (some 3) none none (some 4))
      (tab (some 3) (some 2) none none (some 5))
      (tab (some 1) none (some 4) (some 5) none), by decide⟩⟩⟩

theorem ws01010202 : menu (0,1) (0,1) (0,2) (0,2) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 2) (some 3) (some 5) (some 1))
      (tab (some 2) none none (some 3) (some 4))
      (tab (some 3) none none (some 4) (some 5))
      (tab (some 5) (some 3) (some 4) none none)
      (tab (some 1) (some 4) (some 5) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 3) (some 1) (some 5))
      (tab (some 2) none (some 4) none (some 3))
      (tab (some 3) (some 4) none (some 5) none)
      (tab (some 1) none (some 5) none (some 4))
      (tab (some 5) (some 3) none (some 4) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 3) (some 5) (some 1))
      (tab (some 2) none (some 4) (some 3) none)
      (tab (some 3) (some 4) none none (some 5))
      (tab (some 5) (some 3) none none (some 4))
      (tab (some 1) none (some 5) (some 4) none), by decide⟩⟩⟩

theorem ws01010203 : menu (0,1) (0,1) (0,2) (0,3) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 2) (some 3) (some 1) (some 4))
      (tab (some 2) none none (some 3) (some 5))
      (tab (some 3) none none (some 4) (some 2))
      (tab (some 1) (some 3) (some 4) none none)
      (tab (some 4) (some 5) (some 2) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 2) (some 1) (some 4))
      (tab (some 3) none (some 4) none (some 2))
      (tab (some 2) (some 4) none (some 3) none)
      (tab (some 1) none (some 3) none (some 5))
      (tab (some 4) (some 2) none (some 5) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 3) (some 1) (some 4))
      (tab (some 2) none (some 4) (some 3) none)
      (tab (some 3) (some 4) none none (some 2))
      (tab (some 1) (some 3) none none (some 5))
      (tab (some 4) none (some 2) (some 5) none), by decide⟩⟩⟩

theorem ws01010212 : menu (0,1) (0,1) (0,2) (1,2) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 2) (some 4) (some 1) (some 3))
      (tab (some 2) none none (some 5) (some 4))
      (tab (some 4) none none (some 3) (some 5))
      (tab (some 1) (some 5) (some 3) none none)
      (tab (some 3) (some 4) (some 5) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 4) (some 1) (some 3))
      (tab (some 2) none (some 5) none (some 4))
      (tab (some 4) (some 5) none (some 3) none)
      (tab (some 1) none (some 3) none (some 5))
      (tab (some 3) (some 4) none (some 5) none), by decide⟩,
    ⟨tab (tab none (some 4) (some 2) (some 1) (some 3))
      (tab (some 4) none (some 5) (some 3) none)
      (tab (some 2) (some 5) none none (some 4))
      (tab (some 1) (some 3) none none (some 5))
      (tab (some 3) none (some 4) (some 5) none), by decide⟩⟩⟩

theorem ws01010213 : menu (0,1) (0,1) (0,2) (1,3) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 4) (some 1) (some 2))
      (tab (some 3) none none (some 5) (some 4))
      (tab (some 4) none none (some 3) (some 5))
      (tab (some 1) (some 5) (some 3) none none)
      (tab (some 2) (some 4) (some 5) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 1) (some 2))
      (tab (some 3) none (some 2) none (some 5))
      (tab (some 4) (some 2) none (some 3) none)
      (tab (some 1) none (some 3) none (some 4))
      (tab (some 2) (some 5) none (some 4) none), by decide⟩,
    ⟨tab (tab none (some 4) (some 3) (some 1) (some 2))
      (tab (some 4) none (some 2) (some 3) none)
      (tab (some 3) (some 2) none none (some 5))
      (tab (some 1) (some 3) none none (some 4))
      (tab (some 2) none (some 5) (some 4) none), by decide⟩⟩⟩

theorem ws01010223 : menu (0,1) (0,1) (0,2) (2,3) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 2) (some 3) (some 5) (some 1))
      (tab (some 2) none none (some 3) (some 4))
      (tab (some 3) none none (some 4) (some 5))
      (tab (some 5) (some 3) (some 4) none none)
      (tab (some 1) (some 4) (some 5) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 5) (some 3) (some 1))
      (tab (some 2) none (some 3) none (some 4))
      (tab (some 5) (some 3) none (some 4) none)
      (tab (some 3) none (some 4) none (some 5))
      (tab (some 1) (some 4) none (some 5) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 5) (some 3) (some 1))
      (tab (some 2) none (some 3) (some 4) none)
      (tab (some 5) (some 3) none none (some 4))
      (tab (some 3) (some 4) none none (some 5))
      (tab (some 1) none (some 4) (some 5) none), by decide⟩⟩⟩

theorem ws01010234 : menu (0,1) (0,1) (0,2) (3,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 2) (some 4) (some 1))
      (tab (some 3) none none (some 5) (some 2))
      (tab (some 2) none none (some 3) (some 5))
      (tab (some 4) (some 5) (some 3) none none)
      (tab (some 1) (some 2) (some 5) none none), by decide⟩,
    ⟨tab (tab none (some 4) (some 2) (some 3) (some 1))
      (tab (some 4) none (some 3) none (some 2))
      (tab (some 2) (some 3) none (some 4) none)
      (tab (some 3) none (some 4) none (some 5))
      (tab (some 1) (some 2) none (some 5) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 4) (some 3) (some 1))
      (tab (some 2) none (some 3) (some 4) none)
      (tab (some 4) (some 3) none none (some 2))
      (tab (some 3) (some 4) none none (some 5))
      (tab (some 1) none (some 2) (some 5) none), by decide⟩⟩⟩

theorem ws01011212 : menu (0,1) (0,1) (1,2) (1,2) :=
  ⟨by decide,by decide,by decide,by decide, Or.inr ⟨
    ⟨tab (tab none none (some 2) (some 3) (some 4))
      (tab none none (some 4) (some 5) (some 3))
      (tab (some 2) (some 4) none none (some 5))
      (tab (some 3) (some 5) none none (some 0))
      (tab (some 4) (some 3) (some 5) (some 0) none), by decide⟩,
    ⟨tab (tab none none (some 2) (some 3) (some 4))
      (tab none none (some 3) (some 4) (some 5))
      (tab (some 2) (some 3) none (some 5) none)
      (tab (some 3) (some 4) (some 5) none (some 0))
      (tab (some 4) (some 5) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 2) none (some 3) (some 4))
      (tab (some 2) none (some 4) none (some 5))
      (tab none (some 4) none (some 5) (some 3))
      (tab (some 3) none (some 5) none (some 0))
      (tab (some 4) (some 5) (some 3) (some 0) none), by decide⟩,
    ⟨tab (tab none (some 5) (some 2) none (some 3))
      (tab (some 5) none (some 3) (some 4) none)
      (tab (some 2) (some 3) none (some 5) (some 4))
      (tab none (some 4) (some 5) none (some 0))
      (tab (some 3) none (some 4) (some 0) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 4) (some 3) none)
      (tab (some 2) none none (some 4) (some 5))
      (tab (some 4) none none (some 5) (some 3))
      (tab (some 3) (some 4) (some 5) none (some 0))
      (tab none (some 5) (some 3) (some 0) none), by decide⟩⟩⟩

theorem ws01011213 : menu (0,1) (0,1) (1,2) (1,3) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 2) (some 3) (some 4) (some 5))
      (tab (some 2) none none (some 3) (some 4))
      (tab (some 3) none none (some 5) (some 2))
      (tab (some 4) (some 3) (some 5) none none)
      (tab (some 5) (some 4) (some 2) none none), by decide⟩,
    ⟨tab (tab none (some 4) (some 2) (some 3) (some 5))
      (tab (some 4) none (some 3) none (some 2))
      (tab (some 2) (some 3) none (some 4) none)
      (tab (some 3) none (some 4) none (some 0))
      (tab (some 5) (some 2) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 4) (some 3) (some 5))
      (tab (some 2) none (some 3) (some 4) none)
      (tab (some 4) (some 3) none none (some 2))
      (tab (some 3) (some 4) none none (some 0))
      (tab (some 5) none (some 2) (some 0) none), by decide⟩⟩⟩

theorem ws01011223 : menu (0,1) (0,1) (1,2) (2,3) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 2) (some 3) (some 5) (some 1))
      (tab (some 2) none none (some 3) (some 4))
      (tab (some 3) none none (some 4) (some 5))
      (tab (some 5) (some 3) (some 4) none none)
      (tab (some 1) (some 4) (some 5) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 4) (some 3) (some 1))
      (tab (some 2) none (some 3) none (some 4))
      (tab (some 4) (some 3) none (some 5) none)
      (tab (some 3) none (some 5) none (some 0))
      (tab (some 1) (some 4) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 4) (some 2) (some 3) (some 1))
      (tab (some 4) none (some 3) (some 5) none)
      (tab (some 2) (some 3) none none (some 4))
      (tab (some 3) (some 5) none none (some 0))
      (tab (some 1) none (some 4) (some 0) none), by decide⟩⟩⟩

theorem ws01011234 : menu (0,1) (0,1) (1,2) (3,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 2) (some 4) (some 1))
      (tab (some 3) none none (some 5) (some 2))
      (tab (some 2) none none (some 3) (some 5))
      (tab (some 4) (some 5) (some 3) none none)
      (tab (some 1) (some 2) (some 5) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 2) (some 4) (some 1))
      (tab (some 3) none (some 4) none (some 2))
      (tab (some 2) (some 4) none (some 3) none)
      (tab (some 4) none (some 3) none (some 0))
      (tab (some 1) (some 2) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 3) (some 4) (some 1))
      (tab (some 2) none (some 4) (some 3) none)
      (tab (some 3) (some 4) none none (some 2))
      (tab (some 4) (some 3) none none (some 0))
      (tab (some 1) none (some 2) (some 0) none), by decide⟩⟩⟩

theorem ws01012323 : menu (0,1) (0,1) (2,3) (2,3) :=
  ⟨by decide,by decide,by decide,by decide, Or.inr ⟨
    ⟨tab (tab none none (some 2) (some 5) (some 1))
      (tab none none (some 3) (some 4) (some 5))
      (tab (some 2) (some 3) none none (some 4))
      (tab (some 5) (some 4) none none (some 0))
      (tab (some 1) (some 5) (some 4) (some 0) none), by decide⟩,
    ⟨tab (tab none none (some 2) (some 1) (some 4))
      (tab none none (some 3) (some 4) (some 5))
      (tab (some 2) (some 3) none (some 5) none)
      (tab (some 1) (some 4) (some 5) none (some 0))
      (tab (some 4) (some 5) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 2) none (some 5) (some 1))
      (tab (some 2) none (some 3) none (some 4))
      (tab none (some 3) none (some 4) (some 5))
      (tab (some 5) none (some 4) none (some 0))
      (tab (some 1) (some 4) (some 5) (some 0) none), by decide⟩,
    ⟨tab (tab none (some 5) (some 2) none (some 1))
      (tab (some 5) none (some 3) (some 4) none)
      (tab (some 2) (some 3) none (some 5) (some 4))
      (tab none (some 4) (some 5) none (some 0))
      (tab (some 1) none (some 4) (some 0) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 3) (some 1) none)
      (tab (some 2) none none (some 4) (some 5))
      (tab (some 3) none none (some 5) (some 4))
      (tab (some 1) (some 4) (some 5) none (some 0))
      (tab none (some 5) (some 4) (some 0) none), by decide⟩⟩⟩

theorem ws01012324 : menu (0,1) (0,1) (2,3) (2,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inr ⟨
    ⟨tab (tab none none (some 3) (some 5) (some 1))
      (tab none none (some 2) (some 4) (some 3))
      (tab (some 3) (some 2) none none (some 5))
      (tab (some 5) (some 4) none none (some 0))
      (tab (some 1) (some 3) (some 5) (some 0) none), by decide⟩,
    ⟨tab (tab none none (some 2) (some 1) (some 3))
      (tab none none (some 3) (some 4) (some 5))
      (tab (some 2) (some 3) none (some 5) none)
      (tab (some 1) (some 4) (some 5) none (some 0))
      (tab (some 3) (some 5) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 4) none (some 5) (some 1))
      (tab (some 4) none (some 2) none (some 3))
      (tab none (some 2) none (some 4) (some 5))
      (tab (some 5) none (some 4) none (some 0))
      (tab (some 1) (some 3) (some 5) (some 0) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) none (some 1))
      (tab (some 3) none (some 2) (some 4) none)
      (tab (some 4) (some 2) none (some 5) (some 3))
      (tab none (some 4) (some 5) none (some 0))
      (tab (some 1) none (some 3) (some 0) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 4) (some 1) none)
      (tab (some 2) none none (some 4) (some 5))
      (tab (some 4) none none (some 5) (some 3))
      (tab (some 1) (some 4) (some 5) none (some 0))
      (tab none (some 5) (some 3) (some 0) none), by decide⟩⟩⟩

theorem ws01012345 : menu (0,1) (0,1) (2,3) (4,5) :=
  ⟨by decide,by decide,by decide,by decide, Or.inr ⟨
    ⟨tab (tab none none (some 2) (some 5) (some 1))
      (tab none none (some 5) (some 4) (some 2))
      (tab (some 2) (some 5) none none (some 3))
      (tab (some 5) (some 4) none none (some 0))
      (tab (some 1) (some 2) (some 3) (some 0) none), by decide⟩,
    ⟨tab (tab none none (some 3) (some 1) (some 2))
      (tab none none (some 2) (some 4) (some 3))
      (tab (some 3) (some 2) none (some 5) none)
      (tab (some 1) (some 4) (some 5) none (some 0))
      (tab (some 2) (some 3) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 3) none (some 4) (some 1))
      (tab (some 3) none (some 4) none (some 2))
      (tab none (some 4) none (some 5) (some 3))
      (tab (some 4) none (some 5) none (some 0))
      (tab (some 1) (some 2) (some 3) (some 0) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) none (some 1))
      (tab (some 3) none (some 2) (some 4) none)
      (tab (some 4) (some 2) none (some 5) (some 3))
      (tab none (some 4) (some 5) none (some 0))
      (tab (some 1) none (some 3) (some 0) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 2) (some 1) none)
      (tab (some 3) none none (some 4) (some 2))
      (tab (some 2) none none (some 5) (some 3))
      (tab (some 1) (some 4) (some 5) none (some 0))
      (tab none (some 2) (some 3) (some 0) none), by decide⟩⟩⟩

theorem ws01020304 : menu (0,1) (0,2) (0,3) (0,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 4) (some 3) (some 1) (some 2))
      (tab (some 4) none none (some 2) (some 3))
      (tab (some 3) none none (some 4) (some 1))
      (tab (some 1) (some 2) (some 4) none none)
      (tab (some 2) (some 3) (some 1) none none), by decide⟩,
    ⟨tab (tab none (some 4) (some 1) (some 2) (some 3))
      (tab (some 4) none (some 3) none (some 2))
      (tab (some 1) (some 3) none (some 4) none)
      (tab (some 2) none (some 4) none (some 1))
      (tab (some 3) (some 2) none (some 1) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 4) (some 1) (some 3))
      (tab (some 2) none (some 3) (some 4) none)
      (tab (some 4) (some 3) none none (some 1))
      (tab (some 1) (some 4) none none (some 2))
      (tab (some 3) none (some 1) (some 2) none), by decide⟩⟩⟩

theorem ws01020312 : menu (0,1) (0,2) (0,3) (1,2) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 2) (some 3) (some 1) (some 4))
      (tab (some 2) none none (some 5) (some 3))
      (tab (some 3) none none (some 4) (some 5))
      (tab (some 1) (some 5) (some 4) none none)
      (tab (some 4) (some 3) (some 5) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 4) (some 1) (some 3))
      (tab (some 2) none (some 3) none (some 5))
      (tab (some 4) (some 3) none (some 5) none)
      (tab (some 1) none (some 5) none (some 4))
      (tab (some 3) (some 5) none (some 4) none), by decide⟩,
    ⟨tab (tab none (some 4) (some 1) (some 2) (some 3))
      (tab (some 4) none (some 3) (some 5) none)
      (tab (some 1) (some 3) none none (some 5))
      (tab (some 2) (some 5) none none (some 4))
      (tab (some 3) none (some 5) (some 4) none), by decide⟩⟩⟩

theorem ws01020314 : menu (0,1) (0,2) (0,3) (1,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 1) (some 4) (some 2))
      (tab (some 3) none none (some 2) (some 5))
      (tab (some 1) none none (some 5) (some 3))
      (tab (some 4) (some 2) (some 5) none none)
      (tab (some 2) (some 5) (some 3) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 1) (some 4) (some 3))
      (tab (some 2) none (some 3) none (some 5))
      (tab (some 1) (some 3) none (some 5) none)
      (tab (some 4) none (some 5) none (some 2))
      (tab (some 3) (some 5) none (some 2) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 1) (some 2))
      (tab (some 3) none (some 5) (some 2) none)
      (tab (some 4) (some 5) none none (some 3))
      (tab (some 1) (some 2) none none (some 5))
      (tab (some 2) none (some 3) (some 5) none), by decide⟩⟩⟩

theorem ws01020345 : menu (0,1) (0,2) (0,3) (4,5) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 4) (some 2) (some 1))
      (tab (some 3) none none (some 4) (some 2))
      (tab (some 4) none none (some 1) (some 3))
      (tab (some 2) (some 4) (some 1) none none)
      (tab (some 1) (some 2) (some 3) none none), by decide⟩,
    ⟨tab (tab none (some 4) (some 1) (some 2) (some 3))
      (tab (some 4) none (some 3) none (some 2))
      (tab (some 1) (some 3) none (some 4) none)
      (tab (some 2) none (some 4) none (some 1))
      (tab (some 3) (some 2) none (some 1) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 4) (some 1) (some 3))
      (tab (some 2) none (some 3) (some 4) none)
      (tab (some 4) (some 3) none none (some 1))
      (tab (some 1) (some 4) none none (some 2))
      (tab (some 3) none (some 1) (some 2) none), by decide⟩⟩⟩

theorem ws01021212 : menu (0,1) (0,2) (1,2) (1,2) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 2) (some 1) (some 3) (some 4))
      (tab (some 2) none none (some 4) (some 5))
      (tab (some 1) none none (some 5) (some 3))
      (tab (some 3) (some 4) (some 5) none none)
      (tab (some 4) (some 5) (some 3) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 1) (some 3) (some 4))
      (tab (some 2) none (some 4) none (some 3))
      (tab (some 1) (some 4) none (some 5) none)
      (tab (some 3) none (some 5) none (some 0))
      (tab (some 4) (some 3) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 1) (some 3) (some 4))
      (tab (some 2) none (some 3) (some 4) none)
      (tab (some 1) (some 3) none none (some 5))
      (tab (some 3) (some 4) none none (some 0))
      (tab (some 4) none (some 5) (some 0) none), by decide⟩⟩⟩

theorem ws01021213 : menu (0,1) (0,2) (1,2) (1,3) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 1) (some 5) (some 2))
      (tab (some 3) none none (some 4) (some 5))
      (tab (some 1) none none (some 3) (some 4))
      (tab (some 5) (some 4) (some 3) none none)
      (tab (some 2) (some 5) (some 4) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 1) (some 3) (some 4))
      (tab (some 2) none (some 3) none (some 5))
      (tab (some 1) (some 3) none (some 4) none)
      (tab (some 3) none (some 4) none (some 0))
      (tab (some 4) (some 5) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 4) (some 1) (some 3) (some 2))
      (tab (some 4) none (some 3) (some 5) none)
      (tab (some 1) (some 3) none none (some 4))
      (tab (some 3) (some 5) none none (some 0))
      (tab (some 2) none (some 4) (some 0) none), by decide⟩⟩⟩

theorem ws01021234 : menu (0,1) (0,2) (1,2) (3,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 4) (some 3) (some 5) (some 1))
      (tab (some 4) none none (some 3) (some 2))
      (tab (some 3) none none (some 4) (some 5))
      (tab (some 5) (some 3) (some 4) none none)
      (tab (some 1) (some 2) (some 5) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 5) (some 1))
      (tab (some 3) none (some 5) none (some 2))
      (tab (some 4) (some 5) none (some 3) none)
      (tab (some 5) none (some 3) none (some 0))
      (tab (some 1) (some 2) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 5) (some 2))
      (tab (some 3) none (some 5) (some 4) none)
      (tab (some 4) (some 5) none none (some 1))
      (tab (some 5) (some 4) none none (some 0))
      (tab (some 2) none (some 1) (some 0) none), by decide⟩⟩⟩

theorem ws01021313 : menu (0,1) (0,2) (1,3) (1,3) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 1) (some 2) (some 4))
      (tab (some 3) none none (some 5) (some 2))
      (tab (some 1) none none (some 4) (some 5))
      (tab (some 2) (some 5) (some 4) none none)
      (tab (some 4) (some 2) (some 5) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 1) (some 2) (some 4))
      (tab (some 3) none (some 5) none (some 2))
      (tab (some 1) (some 5) none (some 4) none)
      (tab (some 2) none (some 4) none (some 0))
      (tab (some 4) (some 2) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 1) (some 4) (some 2))
      (tab (some 3) none (some 5) (some 2) none)
      (tab (some 1) (some 5) none none (some 4))
      (tab (some 4) (some 2) none none (some 0))
      (tab (some 2) none (some 4) (some 0) none), by decide⟩⟩⟩

theorem ws01021314 : menu (0,1) (0,2) (1,3) (1,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 1) (some 2) (some 5))
      (tab (some 3) none none (some 5) (some 2))
      (tab (some 1) none none (some 4) (some 3))
      (tab (some 2) (some 5) (some 4) none none)
      (tab (some 5) (some 2) (some 3) none none), by decide⟩,
    ⟨tab (tab none (some 4) (some 1) (some 2) (some 3))
      (tab (some 4) none (some 3) none (some 2))
      (tab (some 1) (some 3) none (some 4) none)
      (tab (some 2) none (some 4) none (some 0))
      (tab (some 3) (some 2) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 1) (some 4) (some 2))
      (tab (some 3) none (some 4) (some 2) none)
      (tab (some 1) (some 4) none none (some 3))
      (tab (some 4) (some 2) none none (some 0))
      (tab (some 2) none (some 3) (some 0) none), by decide⟩⟩⟩

theorem ws01021323 : menu (0,1) (0,2) (1,3) (2,3) :=
  ⟨by decide,by decide,by decide,by decide, Or.inr ⟨
    ⟨tab (tab none none (some 4) (some 2) (some 1))
      (tab none none (some 3) (some 5) (some 4))
      (tab (some 4) (some 3) none none (some 5))
      (tab (some 2) (some 5) none none (some 0))
      (tab (some 1) (some 4) (some 5) (some 0) none), by decide⟩,
    ⟨tab (tab none none (some 5) (some 2) (some 1))
      (tab none none (some 3) (some 5) (some 4))
      (tab (some 5) (some 3) none (some 4) none)
      (tab (some 2) (some 5) (some 4) none (some 0))
      (tab (some 1) (some 4) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 2) none (some 5) (some 1))
      (tab (some 2) none (some 3) none (some 4))
      (tab none (some 3) none (some 4) (some 5))
      (tab (some 5) none (some 4) none (some 0))
      (tab (some 1) (some 4) (some 5) (some 0) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 1) none (some 4))
      (tab (some 2) none (some 3) (some 5) none)
      (tab (some 1) (some 3) none (some 4) (some 5))
      (tab none (some 5) (some 4) none (some 0))
      (tab (some 4) none (some 5) (some 0) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 1) (some 5) none)
      (tab (some 3) none none (some 2) (some 4))
      (tab (some 1) none none (some 4) (some 5))
      (tab (some 5) (some 2) (some 4) none (some 0))
      (tab none (some 4) (some 5) (some 0) none), by decide⟩⟩⟩

theorem ws01021324 : menu (0,1) (0,2) (1,3) (2,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 4) (some 3) (some 2) (some 1))
      (tab (some 4) none none (some 5) (some 3))
      (tab (some 3) none none (some 4) (some 5))
      (tab (some 2) (some 5) (some 4) none none)
      (tab (some 1) (some 3) (some 5) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 3) (some 4) (some 1))
      (tab (some 2) none (some 4) none (some 3))
      (tab (some 3) (some 4) none (some 5) none)
      (tab (some 4) none (some 5) none (some 0))
      (tab (some 1) (some 3) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 1) (some 2) (some 5))
      (tab (some 3) none (some 5) (some 4) none)
      (tab (some 1) (some 5) none none (some 3))
      (tab (some 2) (some 4) none none (some 0))
      (tab (some 5) none (some 3) (some 0) none), by decide⟩⟩⟩

theorem ws01021334 : menu (0,1) (0,2) (1,3) (3,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 4) (some 3) (some 2) (some 1))
      (tab (some 4) none none (some 5) (some 2))
      (tab (some 3) none none (some 4) (some 5))
      (tab (some 2) (some 5) (some 4) none none)
      (tab (some 1) (some 2) (some 5) none none), by decide⟩,
    ⟨tab (tab none (some 4) (some 3) (some 2) (some 1))
      (tab (some 4) none (some 5) none (some 2))
      (tab (some 3) (some 5) none (some 4) none)
      (tab (some 2) none (some 4) none (some 0))
      (tab (some 1) (some 2) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 5) (some 4) (some 2))
      (tab (some 3) none (some 4) (some 2) none)
      (tab (some 5) (some 4) none none (some 1))
      (tab (some 4) (some 2) none none (some 0))
      (tab (some 2) none (some 1) (some 0) none), by decide⟩⟩⟩

theorem ws01021345 : menu (0,1) (0,2) (1,3) (4,5) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 4) (some 2) (some 1))
      (tab (some 3) none none (some 4) (some 2))
      (tab (some 4) none none (some 5) (some 3))
      (tab (some 2) (some 4) (some 5) none none)
      (tab (some 1) (some 2) (some 3) none none), by decide⟩,
    ⟨tab (tab none (some 4) (some 3) (some 2) (some 1))
      (tab (some 4) none (some 5) none (some 2))
      (tab (some 3) (some 5) none (some 4) none)
      (tab (some 2) none (some 4) none (some 0))
      (tab (some 1) (some 2) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 5) (some 4) (some 2))
      (tab (some 3) none (some 4) (some 2) none)
      (tab (some 5) (some 4) none none (some 1))
      (tab (some 4) (some 2) none none (some 0))
      (tab (some 2) none (some 1) (some 0) none), by decide⟩⟩⟩

theorem ws01023434 : menu (0,1) (0,2) (3,4) (3,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 4) (some 1) (some 2))
      (tab (some 3) none none (some 2) (some 5))
      (tab (some 4) none none (some 5) (some 1))
      (tab (some 1) (some 2) (some 5) none none)
      (tab (some 2) (some 5) (some 1) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 2) (some 1))
      (tab (some 3) none (some 5) none (some 2))
      (tab (some 4) (some 5) none (some 1) none)
      (tab (some 2) none (some 1) none (some 0))
      (tab (some 1) (some 2) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 1) (some 2))
      (tab (some 3) none (some 5) (some 2) none)
      (tab (some 4) (some 5) none none (some 1))
      (tab (some 1) (some 2) none none (some 0))
      (tab (some 2) none (some 1) (some 0) none), by decide⟩⟩⟩

theorem ws01023435 : menu (0,1) (0,2) (3,4) (3,5) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 4) (some 1) (some 2))
      (tab (some 3) none none (some 2) (some 4))
      (tab (some 4) none none (some 5) (some 1))
      (tab (some 1) (some 2) (some 5) none none)
      (tab (some 2) (some 4) (some 1) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 2) (some 1))
      (tab (some 3) none (some 5) none (some 2))
      (tab (some 4) (some 5) none (some 1) none)
      (tab (some 2) none (some 1) none (some 0))
      (tab (some 1) (some 2) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 1) (some 2))
      (tab (some 3) none (some 5) (some 2) none)
      (tab (some 4) (some 5) none none (some 1))
      (tab (some 1) (some 2) none none (some 0))
      (tab (some 2) none (some 1) (some 0) none), by decide⟩⟩⟩

theorem ws01121212 : menu (0,1) (1,2) (1,2) (1,2) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 2) (some 3) (some 4) (some 5))
      (tab (some 2) none none (some 3) (some 4))
      (tab (some 3) none none (some 5) (some 0))
      (tab (some 4) (some 3) (some 5) none none)
      (tab (some 5) (some 4) (some 0) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 3) (some 4) (some 5))
      (tab (some 2) none (some 4) none (some 3))
      (tab (some 3) (some 4) none (some 5) none)
      (tab (some 4) none (some 5) none (some 0))
      (tab (some 5) (some 3) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 3) (some 4) (some 5))
      (tab (some 2) none (some 4) (some 5) none)
      (tab (some 3) (some 4) none none (some 0))
      (tab (some 4) (some 5) none none (some 3))
      (tab (some 5) none (some 0) (some 3) none), by decide⟩⟩⟩

theorem ws01121213 : menu (0,1) (1,2) (1,2) (1,3) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 2) (some 3) (some 4) (some 5))
      (tab (some 2) none none (some 3) (some 4))
      (tab (some 3) none none (some 5) (some 0))
      (tab (some 4) (some 3) (some 5) none none)
      (tab (some 5) (some 4) (some 0) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 4) (some 3) (some 5))
      (tab (some 2) none (some 3) none (some 4))
      (tab (some 4) (some 3) none (some 5) none)
      (tab (some 3) none (some 5) none (some 0))
      (tab (some 5) (some 4) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 3) (some 4) (some 5))
      (tab (some 2) none (some 5) (some 3) none)
      (tab (some 3) (some 5) none none (some 4))
      (tab (some 4) (some 3) none none (some 0))
      (tab (some 5) none (some 4) (some 0) none), by decide⟩⟩⟩

theorem ws01121223 : menu (0,1) (1,2) (1,2) (2,3) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 2) (some 3) (some 4) (some 1))
      (tab (some 2) none none (some 3) (some 4))
      (tab (some 3) none none (some 0) (some 5))
      (tab (some 4) (some 3) (some 0) none none)
      (tab (some 1) (some 4) (some 5) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 4) (some 3) (some 1))
      (tab (some 2) none (some 3) none (some 4))
      (tab (some 4) (some 3) none (some 0) none)
      (tab (some 3) none (some 0) none (some 5))
      (tab (some 1) (some 4) none (some 5) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 3) (some 4) (some 1))
      (tab (some 2) none (some 4) (some 3) none)
      (tab (some 3) (some 4) none none (some 0))
      (tab (some 4) (some 3) none none (some 5))
      (tab (some 1) none (some 0) (some 5) none), by decide⟩⟩⟩

theorem ws01121234 : menu (0,1) (1,2) (1,2) (3,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 4) (some 5) (some 1))
      (tab (some 3) none none (some 4) (some 2))
      (tab (some 4) none none (some 3) (some 0))
      (tab (some 5) (some 4) (some 3) none none)
      (tab (some 1) (some 2) (some 0) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 5) (some 1))
      (tab (some 3) none (some 5) none (some 2))
      (tab (some 4) (some 5) none (some 3) none)
      (tab (some 5) none (some 3) none (some 0))
      (tab (some 1) (some 2) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 4) (some 3) (some 1))
      (tab (some 2) none (some 3) (some 4) none)
      (tab (some 4) (some 3) none none (some 0))
      (tab (some 3) (some 4) none none (some 5))
      (tab (some 1) none (some 0) (some 5) none), by decide⟩⟩⟩

theorem ws01121314 : menu (0,1) (1,2) (1,3) (1,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 4) (some 3) (some 5) (some 2))
      (tab (some 4) none none (some 2) (some 3))
      (tab (some 3) none none (some 0) (some 5))
      (tab (some 5) (some 2) (some 0) none none)
      (tab (some 2) (some 3) (some 5) none none), by decide⟩,
    ⟨tab (tab none (some 4) (some 3) (some 5) (some 2))
      (tab (some 4) none (some 5) none (some 3))
      (tab (some 3) (some 5) none (some 4) none)
      (tab (some 5) none (some 4) none (some 0))
      (tab (some 2) (some 3) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 5) (some 3) (some 4) (some 2))
      (tab (some 5) none (some 4) (some 2) none)
      (tab (some 3) (some 4) none none (some 0))
      (tab (some 4) (some 2) none none (some 5))
      (tab (some 2) none (some 0) (some 5) none), by decide⟩⟩⟩

theorem ws01121323 : menu (0,1) (1,2) (1,3) (2,3) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 4) (some 5) (some 1))
      (tab (some 3) none none (some 2) (some 4))
      (tab (some 4) none none (some 0) (some 5))
      (tab (some 5) (some 2) (some 0) none none)
      (tab (some 1) (some 4) (some 5) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 5) (some 4) (some 1))
      (tab (some 2) none (some 3) none (some 4))
      (tab (some 5) (some 3) none (some 0) none)
      (tab (some 4) none (some 0) none (some 5))
      (tab (some 1) (some 4) none (some 5) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 3) (some 4) (some 1))
      (tab (some 2) none (some 4) (some 5) none)
      (tab (some 3) (some 4) none none (some 5))
      (tab (some 4) (some 5) none none (some 0))
      (tab (some 1) none (some 5) (some 0) none), by decide⟩⟩⟩

theorem ws01121324 : menu (0,1) (1,2) (1,3) (2,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 4) (some 3) (some 2) (some 1))
      (tab (some 4) none none (some 5) (some 3))
      (tab (some 3) none none (some 4) (some 0))
      (tab (some 2) (some 5) (some 4) none none)
      (tab (some 1) (some 3) (some 0) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 3) (some 4) (some 1))
      (tab (some 2) none (some 4) none (some 3))
      (tab (some 3) (some 4) none (some 0) none)
      (tab (some 4) none (some 0) none (some 5))
      (tab (some 1) (some 3) none (some 5) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 4) (some 5) (some 1))
      (tab (some 2) none (some 5) (some 4) none)
      (tab (some 4) (some 5) none none (some 3))
      (tab (some 5) (some 4) none none (some 0))
      (tab (some 1) none (some 3) (some 0) none), by decide⟩⟩⟩

theorem ws01121345 : menu (0,1) (1,2) (1,3) (4,5) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 4) (some 2) (some 1))
      (tab (some 3) none none (some 4) (some 2))
      (tab (some 4) none none (some 0) (some 3))
      (tab (some 2) (some 4) (some 0) none none)
      (tab (some 1) (some 2) (some 3) none none), by decide⟩,
    ⟨tab (tab none (some 4) (some 3) (some 2) (some 1))
      (tab (some 4) none (some 5) none (some 2))
      (tab (some 3) (some 5) none (some 4) none)
      (tab (some 2) none (some 4) none (some 0))
      (tab (some 1) (some 2) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 3) (some 4) (some 1))
      (tab (some 2) none (some 4) (some 5) none)
      (tab (some 3) (some 4) none none (some 0))
      (tab (some 4) (some 5) none none (some 2))
      (tab (some 1) none (some 0) (some 2) none), by decide⟩⟩⟩

theorem ws01122323 : menu (0,1) (1,2) (2,3) (2,3) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 2) (some 3) (some 1) (some 4))
      (tab (some 2) none none (some 4) (some 5))
      (tab (some 3) none none (some 5) (some 0))
      (tab (some 1) (some 4) (some 5) none none)
      (tab (some 4) (some 5) (some 0) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 3) (some 4) (some 1))
      (tab (some 2) none (some 5) none (some 4))
      (tab (some 3) (some 5) none (some 0) none)
      (tab (some 4) none (some 0) none (some 5))
      (tab (some 1) (some 4) none (some 5) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 3) (some 1) (some 4))
      (tab (some 2) none (some 5) (some 4) none)
      (tab (some 3) (some 5) none none (some 0))
      (tab (some 1) (some 4) none none (some 5))
      (tab (some 4) none (some 0) (some 5) none), by decide⟩⟩⟩

theorem ws01122324 : menu (0,1) (1,2) (2,3) (2,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 2) (some 4) (some 1) (some 3))
      (tab (some 2) none none (some 4) (some 5))
      (tab (some 4) none none (some 5) (some 0))
      (tab (some 1) (some 4) (some 5) none none)
      (tab (some 3) (some 5) (some 0) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 3) (some 4) (some 1))
      (tab (some 2) none (some 4) none (some 3))
      (tab (some 3) (some 4) none (some 0) none)
      (tab (some 4) none (some 0) none (some 5))
      (tab (some 1) (some 3) none (some 5) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 4) (some 1) (some 3))
      (tab (some 2) none (some 3) (some 4) none)
      (tab (some 4) (some 3) none none (some 0))
      (tab (some 1) (some 4) none none (some 5))
      (tab (some 3) none (some 0) (some 5) none), by decide⟩⟩⟩

theorem ws01122334 : menu (0,1) (1,2) (2,3) (3,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 4) (some 1) (some 2))
      (tab (some 3) none none (some 4) (some 5))
      (tab (some 4) none none (some 5) (some 0))
      (tab (some 1) (some 4) (some 5) none none)
      (tab (some 2) (some 5) (some 0) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 5) (some 4) (some 1))
      (tab (some 3) none (some 4) none (some 2))
      (tab (some 5) (some 4) none (some 0) none)
      (tab (some 4) none (some 0) none (some 5))
      (tab (some 1) (some 2) none (some 5) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 1) (some 2))
      (tab (some 3) none (some 5) (some 4) none)
      (tab (some 4) (some 5) none none (some 0))
      (tab (some 1) (some 4) none none (some 5))
      (tab (some 2) none (some 0) (some 5) none), by decide⟩⟩⟩

theorem ws01122345 : menu (0,1) (1,2) (2,3) (4,5) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 5) (some 3) (some 1) (some 2))
      (tab (some 5) none none (some 4) (some 3))
      (tab (some 3) none none (some 5) (some 0))
      (tab (some 1) (some 4) (some 5) none none)
      (tab (some 2) (some 3) (some 0) none none), by decide⟩,
    ⟨tab (tab none (some 5) (some 3) (some 4) (some 1))
      (tab (some 5) none (some 4) none (some 2))
      (tab (some 3) (some 4) none (some 5) none)
      (tab (some 4) none (some 5) none (some 0))
      (tab (some 1) (some 2) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 1) (some 2))
      (tab (some 3) none (some 5) (some 4) none)
      (tab (some 4) (some 5) none none (some 3))
      (tab (some 1) (some 4) none none (some 0))
      (tab (some 2) none (some 3) (some 0) none), by decide⟩⟩⟩

theorem ws01123434 : menu (0,1) (1,2) (3,4) (3,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 4) (some 1) (some 2))
      (tab (some 3) none none (some 2) (some 5))
      (tab (some 4) none none (some 5) (some 0))
      (tab (some 1) (some 2) (some 5) none none)
      (tab (some 2) (some 5) (some 0) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 2) (some 1))
      (tab (some 3) none (some 5) none (some 2))
      (tab (some 4) (some 5) none (some 0) none)
      (tab (some 2) none (some 0) none (some 5))
      (tab (some 1) (some 2) none (some 5) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 1) (some 2))
      (tab (some 3) none (some 5) (some 2) none)
      (tab (some 4) (some 5) none none (some 0))
      (tab (some 1) (some 2) none none (some 5))
      (tab (some 2) none (some 0) (some 5) none), by decide⟩⟩⟩

theorem ws01123435 : menu (0,1) (1,2) (3,4) (3,5) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 4) (some 1) (some 2))
      (tab (some 3) none none (some 2) (some 4))
      (tab (some 4) none none (some 5) (some 0))
      (tab (some 1) (some 2) (some 5) none none)
      (tab (some 2) (some 4) (some 0) none none), by decide⟩,
    ⟨tab (tab none (some 5) (some 3) (some 2) (some 1))
      (tab (some 5) none (some 4) none (some 2))
      (tab (some 3) (some 4) none (some 5) none)
      (tab (some 2) none (some 5) none (some 0))
      (tab (some 1) (some 2) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 4) (some 3) (some 1) (some 2))
      (tab (some 4) none (some 5) (some 2) none)
      (tab (some 3) (some 5) none none (some 4))
      (tab (some 1) (some 2) none none (some 0))
      (tab (some 2) none (some 4) (some 0) none), by decide⟩⟩⟩

theorem ws01232323 : menu (0,1) (2,3) (2,3) (2,3) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 2) (some 5) (some 1) (some 4))
      (tab (some 2) none none (some 4) (some 5))
      (tab (some 5) none none (some 0) (some 1))
      (tab (some 1) (some 4) (some 0) none none)
      (tab (some 4) (some 5) (some 1) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 1) (some 5) (some 4))
      (tab (some 2) none (some 4) none (some 5))
      (tab (some 1) (some 4) none (some 0) none)
      (tab (some 5) none (some 0) none (some 1))
      (tab (some 4) (some 5) none (some 1) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 1) (some 4) (some 5))
      (tab (some 2) none (some 4) (some 5) none)
      (tab (some 1) (some 4) none none (some 0))
      (tab (some 4) (some 5) none none (some 1))
      (tab (some 5) none (some 0) (some 1) none), by decide⟩⟩⟩

theorem ws01232324 : menu (0,1) (2,3) (2,3) (2,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 2) (some 4) (some 1) (some 3))
      (tab (some 2) none none (some 4) (some 5))
      (tab (some 4) none none (some 0) (some 1))
      (tab (some 1) (some 4) (some 0) none none)
      (tab (some 3) (some 5) (some 1) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 1) (some 4) (some 3))
      (tab (some 2) none (some 4) none (some 5))
      (tab (some 1) (some 4) none (some 0) none)
      (tab (some 4) none (some 0) none (some 1))
      (tab (some 3) (some 5) none (some 1) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 1) (some 4) (some 3))
      (tab (some 2) none (some 4) (some 5) none)
      (tab (some 1) (some 4) none none (some 0))
      (tab (some 4) (some 5) none none (some 1))
      (tab (some 3) none (some 0) (some 1) none), by decide⟩⟩⟩

theorem ws01232345 : menu (0,1) (2,3) (2,3) (4,5) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 5) (some 4) (some 1) (some 2))
      (tab (some 5) none none (some 4) (some 3))
      (tab (some 4) none none (some 0) (some 1))
      (tab (some 1) (some 4) (some 0) none none)
      (tab (some 2) (some 3) (some 1) none none), by decide⟩,
    ⟨tab (tab none (some 5) (some 1) (some 4) (some 2))
      (tab (some 5) none (some 4) none (some 3))
      (tab (some 1) (some 4) none (some 0) none)
      (tab (some 4) none (some 0) none (some 1))
      (tab (some 2) (some 3) none (some 1) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 1) (some 4) (some 3))
      (tab (some 2) none (some 4) (some 5) none)
      (tab (some 1) (some 4) none none (some 0))
      (tab (some 4) (some 5) none none (some 1))
      (tab (some 3) none (some 0) (some 1) none), by decide⟩⟩⟩

theorem ws01232425 : menu (0,1) (2,3) (2,4) (2,5) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 2) (some 4) (some 1) (some 3))
      (tab (some 2) none none (some 3) (some 4))
      (tab (some 4) none none (some 0) (some 1))
      (tab (some 1) (some 3) (some 0) none none)
      (tab (some 3) (some 4) (some 1) none none), by decide⟩,
    ⟨tab (tab none (some 2) (some 1) (some 3) (some 4))
      (tab (some 2) none (some 4) none (some 3))
      (tab (some 1) (some 4) none (some 0) none)
      (tab (some 3) none (some 0) none (some 1))
      (tab (some 4) (some 3) none (some 1) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 1) (some 3) (some 4))
      (tab (some 2) none (some 4) (some 5) none)
      (tab (some 1) (some 4) none none (some 0))
      (tab (some 3) (some 5) none none (some 1))
      (tab (some 4) none (some 0) (some 1) none), by decide⟩⟩⟩

theorem ws01232434 : menu (0,1) (2,3) (2,4) (3,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 4) (some 5) (some 1) (some 2))
      (tab (some 4) none none (some 3) (some 5))
      (tab (some 5) none none (some 0) (some 1))
      (tab (some 1) (some 3) (some 0) none none)
      (tab (some 2) (some 5) (some 1) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 1) (some 5) (some 2))
      (tab (some 3) none (some 4) none (some 5))
      (tab (some 1) (some 4) none (some 0) none)
      (tab (some 5) none (some 0) none (some 1))
      (tab (some 2) (some 5) none (some 1) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 1) (some 3) (some 5))
      (tab (some 2) none (some 4) (some 5) none)
      (tab (some 1) (some 4) none none (some 0))
      (tab (some 3) (some 5) none none (some 1))
      (tab (some 5) none (some 0) (some 1) none), by decide⟩⟩⟩

theorem ws01232435 : menu (0,1) (2,3) (2,4) (3,5) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 5) (some 4) (some 1) (some 2))
      (tab (some 5) none none (some 3) (some 4))
      (tab (some 4) none none (some 0) (some 1))
      (tab (some 1) (some 3) (some 0) none none)
      (tab (some 2) (some 4) (some 1) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 1) (some 5) (some 4))
      (tab (some 3) none (some 4) none (some 2))
      (tab (some 1) (some 4) none (some 0) none)
      (tab (some 5) none (some 0) none (some 1))
      (tab (some 4) (some 2) none (some 1) none), by decide⟩,
    ⟨tab (tab none (some 2) (some 1) (some 3) (some 4))
      (tab (some 2) none (some 4) (some 5) none)
      (tab (some 1) (some 4) none none (some 0))
      (tab (some 3) (some 5) none none (some 1))
      (tab (some 4) none (some 0) (some 1) none), by decide⟩⟩⟩

theorem ws12121212 : menu (1,2) (1,2) (1,2) (1,2) :=
  ⟨by decide,by decide,by decide,by decide, Or.inr ⟨
    ⟨tab (tab none none (some 3) (some 4) (some 5))
      (tab none none (some 5) (some 0) (some 4))
      (tab (some 3) (some 5) none none (some 0))
      (tab (some 4) (some 0) none none (some 3))
      (tab (some 5) (some 4) (some 0) (some 3) none), by decide⟩,
    ⟨tab (tab none none (some 3) (some 4) (some 5))
      (tab none none (some 4) (some 5) (some 0))
      (tab (some 3) (some 4) none (some 0) none)
      (tab (some 4) (some 5) (some 0) none (some 3))
      (tab (some 5) (some 0) none (some 3) none), by decide⟩,
    ⟨tab (tab none (some 3) none (some 4) (some 5))
      (tab (some 3) none (some 5) none (some 0))
      (tab none (some 5) none (some 0) (some 4))
      (tab (some 4) none (some 0) none (some 3))
      (tab (some 5) (some 0) (some 4) (some 3) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) none (some 5))
      (tab (some 3) none (some 0) (some 4) none)
      (tab (some 4) (some 0) none (some 5) (some 3))
      (tab none (some 4) (some 5) none (some 0))
      (tab (some 5) none (some 3) (some 0) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 5) none)
      (tab (some 3) none none (some 0) (some 5))
      (tab (some 4) none none (some 3) (some 0))
      (tab (some 5) (some 0) (some 3) none (some 4))
      (tab none (some 5) (some 0) (some 4) none), by decide⟩⟩⟩

theorem ws12121213 : menu (1,2) (1,2) (1,2) (1,3) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 4) (some 5) (some 2))
      (tab (some 3) none none (some 0) (some 4))
      (tab (some 4) none none (some 3) (some 0))
      (tab (some 5) (some 0) (some 3) none none)
      (tab (some 2) (some 4) (some 0) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 5) (some 2))
      (tab (some 3) none (some 0) none (some 4))
      (tab (some 4) (some 0) none (some 3) none)
      (tab (some 5) none (some 3) none (some 0))
      (tab (some 2) (some 4) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 5) (some 2))
      (tab (some 3) none (some 0) (some 4) none)
      (tab (some 4) (some 0) none none (some 5))
      (tab (some 5) (some 4) none none (some 0))
      (tab (some 2) none (some 5) (some 0) none), by decide⟩⟩⟩

theorem ws12121234 : menu (1,2) (1,2) (1,2) (3,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 4) (some 3) (some 5) (some 1))
      (tab (some 4) none none (some 3) (some 0))
      (tab (some 3) none none (some 0) (some 5))
      (tab (some 5) (some 3) (some 0) none none)
      (tab (some 1) (some 0) (some 5) none none), by decide⟩,
    ⟨tab (tab none (some 4) (some 5) (some 3) (some 1))
      (tab (some 4) none (some 3) none (some 0))
      (tab (some 5) (some 3) none (some 0) none)
      (tab (some 3) none (some 0) none (some 5))
      (tab (some 1) (some 0) none (some 5) none), by decide⟩,
    ⟨tab (tab none (some 4) (some 5) (some 3) (some 1))
      (tab (some 4) none (some 3) (some 0) none)
      (tab (some 5) (some 3) none none (some 0))
      (tab (some 3) (some 0) none none (some 5))
      (tab (some 1) none (some 0) (some 5) none), by decide⟩⟩⟩

theorem ws12121313 : menu (1,2) (1,2) (1,3) (1,3) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 4) (some 2) (some 5))
      (tab (some 3) none none (some 0) (some 4))
      (tab (some 4) none none (some 5) (some 0))
      (tab (some 2) (some 0) (some 5) none none)
      (tab (some 5) (some 4) (some 0) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 2) (some 5))
      (tab (some 3) none (some 0) none (some 4))
      (tab (some 4) (some 0) none (some 5) none)
      (tab (some 2) none (some 5) none (some 0))
      (tab (some 5) (some 4) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 2) (some 5))
      (tab (some 3) none (some 5) (some 0) none)
      (tab (some 4) (some 5) none none (some 0))
      (tab (some 2) (some 0) none none (some 4))
      (tab (some 5) none (some 0) (some 4) none), by decide⟩⟩⟩

theorem ws12121314 : menu (1,2) (1,2) (1,3) (1,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 4) (some 2) (some 5))
      (tab (some 3) none none (some 4) (some 0))
      (tab (some 4) none none (some 0) (some 3))
      (tab (some 2) (some 4) (some 0) none none)
      (tab (some 5) (some 0) (some 3) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 5) (some 4) (some 2))
      (tab (some 3) none (some 4) none (some 0))
      (tab (some 5) (some 4) none (some 0) none)
      (tab (some 4) none (some 0) none (some 5))
      (tab (some 2) (some 0) none (some 5) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 2) (some 5))
      (tab (some 3) none (some 0) (some 4) none)
      (tab (some 4) (some 0) none none (some 3))
      (tab (some 2) (some 4) none none (some 0))
      (tab (some 5) none (some 3) (some 0) none), by decide⟩⟩⟩

theorem ws12121323 : menu (1,2) (1,2) (1,3) (2,3) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 4) (some 2) (some 1))
      (tab (some 3) none none (some 4) (some 0))
      (tab (some 4) none none (some 0) (some 5))
      (tab (some 2) (some 4) (some 0) none none)
      (tab (some 1) (some 0) (some 5) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 2) (some 1))
      (tab (some 3) none (some 0) none (some 4))
      (tab (some 4) (some 0) none (some 5) none)
      (tab (some 2) none (some 5) none (some 0))
      (tab (some 1) (some 4) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 2) (some 1))
      (tab (some 3) none (some 0) (some 4) none)
      (tab (some 4) (some 0) none none (some 5))
      (tab (some 2) (some 4) none none (some 0))
      (tab (some 1) none (some 5) (some 0) none), by decide⟩⟩⟩

theorem ws12121324 : menu (1,2) (1,2) (1,3) (2,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 4) (some 2) (some 1))
      (tab (some 3) none none (some 4) (some 0))
      (tab (some 4) none none (some 0) (some 3))
      (tab (some 2) (some 4) (some 0) none none)
      (tab (some 1) (some 0) (some 3) none none), by decide⟩,
    ⟨tab (tab none (some 4) (some 3) (some 2) (some 1))
      (tab (some 4) none (some 0) none (some 3))
      (tab (some 3) (some 0) none (some 4) none)
      (tab (some 2) none (some 4) none (some 0))
      (tab (some 1) (some 3) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 2) (some 1))
      (tab (some 3) none (some 0) (some 4) none)
      (tab (some 4) (some 0) none none (some 3))
      (tab (some 2) (some 4) none none (some 0))
      (tab (some 1) none (some 3) (some 0) none), by decide⟩⟩⟩

theorem ws12121334 : menu (1,2) (1,2) (1,3) (3,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 4) (some 3) (some 2) (some 1))
      (tab (some 4) none none (some 5) (some 0))
      (tab (some 3) none none (some 0) (some 5))
      (tab (some 2) (some 5) (some 0) none none)
      (tab (some 1) (some 0) (some 5) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 5) (some 4) (some 1))
      (tab (some 3) none (some 4) none (some 0))
      (tab (some 5) (some 4) none (some 0) none)
      (tab (some 4) none (some 0) none (some 2))
      (tab (some 1) (some 0) none (some 2) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 5) (some 4) (some 1))
      (tab (some 3) none (some 4) (some 0) none)
      (tab (some 5) (some 4) none none (some 0))
      (tab (some 4) (some 0) none none (some 2))
      (tab (some 1) none (some 0) (some 2) none), by decide⟩⟩⟩

theorem ws12121345 : menu (1,2) (1,2) (1,3) (4,5) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 4) (some 2) (some 1))
      (tab (some 3) none none (some 4) (some 0))
      (tab (some 4) none none (some 0) (some 3))
      (tab (some 2) (some 4) (some 0) none none)
      (tab (some 1) (some 0) (some 3) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 5) (some 4) (some 1))
      (tab (some 3) none (some 4) none (some 0))
      (tab (some 5) (some 4) none (some 0) none)
      (tab (some 4) none (some 0) none (some 2))
      (tab (some 1) (some 0) none (some 2) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 5) (some 4) (some 1))
      (tab (some 3) none (some 4) (some 0) none)
      (tab (some 5) (some 4) none none (some 0))
      (tab (some 4) (some 0) none none (some 2))
      (tab (some 1) none (some 0) (some 2) none), by decide⟩⟩⟩

theorem ws12123434 : menu (1,2) (1,2) (3,4) (3,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 4) (some 1) (some 2))
      (tab (some 3) none none (some 0) (some 5))
      (tab (some 4) none none (some 5) (some 0))
      (tab (some 1) (some 0) (some 5) none none)
      (tab (some 2) (some 5) (some 0) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 1) (some 2))
      (tab (some 3) none (some 5) none (some 0))
      (tab (some 4) (some 5) none (some 0) none)
      (tab (some 1) none (some 0) none (some 5))
      (tab (some 2) (some 0) none (some 5) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 1) (some 2))
      (tab (some 3) none (some 5) (some 0) none)
      (tab (some 4) (some 5) none none (some 0))
      (tab (some 1) (some 0) none none (some 5))
      (tab (some 2) none (some 0) (some 5) none), by decide⟩⟩⟩

theorem ws12123435 : menu (1,2) (1,2) (3,4) (3,5) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 4) (some 1) (some 2))
      (tab (some 3) none none (some 0) (some 4))
      (tab (some 4) none none (some 5) (some 0))
      (tab (some 1) (some 0) (some 5) none none)
      (tab (some 2) (some 4) (some 0) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 5) (some 2) (some 4))
      (tab (some 3) none (some 4) none (some 0))
      (tab (some 5) (some 4) none (some 0) none)
      (tab (some 2) none (some 0) none (some 1))
      (tab (some 4) (some 0) none (some 1) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 5) (some 2) (some 4))
      (tab (some 3) none (some 4) (some 0) none)
      (tab (some 5) (some 4) none none (some 0))
      (tab (some 2) (some 0) none none (some 1))
      (tab (some 4) none (some 0) (some 1) none), by decide⟩⟩⟩

theorem ws12131415 : menu (1,2) (1,3) (1,4) (1,5) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 5) (some 2) (some 4))
      (tab (some 3) none none (some 5) (some 0))
      (tab (some 5) none none (some 0) (some 2))
      (tab (some 2) (some 5) (some 0) none none)
      (tab (some 4) (some 0) (some 2) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 5) (some 2) (some 4))
      (tab (some 3) none (some 4) none (some 0))
      (tab (some 5) (some 4) none (some 0) none)
      (tab (some 2) none (some 0) none (some 3))
      (tab (some 4) (some 0) none (some 3) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 5) (some 2) (some 4))
      (tab (some 3) none (some 0) (some 5) none)
      (tab (some 5) (some 0) none none (some 2))
      (tab (some 2) (some 5) none none (some 0))
      (tab (some 4) none (some 2) (some 0) none), by decide⟩⟩⟩

theorem ws12131423 : menu (1,2) (1,3) (1,4) (2,3) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 4) (some 2) (some 1))
      (tab (some 3) none none (some 0) (some 4))
      (tab (some 4) none none (some 5) (some 0))
      (tab (some 2) (some 0) (some 5) none none)
      (tab (some 1) (some 4) (some 0) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 2) (some 1))
      (tab (some 3) none (some 0) none (some 4))
      (tab (some 4) (some 0) none (some 5) none)
      (tab (some 2) none (some 5) none (some 0))
      (tab (some 1) (some 4) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 4) (some 2) (some 5) (some 1))
      (tab (some 4) none (some 0) (some 3) none)
      (tab (some 2) (some 0) none none (some 4))
      (tab (some 5) (some 3) none none (some 0))
      (tab (some 1) none (some 4) (some 0) none), by decide⟩⟩⟩

theorem ws12131425 : menu (1,2) (1,3) (1,4) (2,5) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 4) (some 2) (some 3) (some 1))
      (tab (some 4) none none (some 0) (some 3))
      (tab (some 2) none none (some 5) (some 0))
      (tab (some 3) (some 0) (some 5) none none)
      (tab (some 1) (some 3) (some 0) none none), by decide⟩,
    ⟨tab (tab none (some 4) (some 2) (some 3) (some 1))
      (tab (some 4) none (some 0) none (some 3))
      (tab (some 2) (some 0) none (some 5) none)
      (tab (some 3) none (some 5) none (some 0))
      (tab (some 1) (some 3) none (some 0) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 2) (some 1))
      (tab (some 3) none (some 5) (some 0) none)
      (tab (some 4) (some 5) none none (some 0))
      (tab (some 2) (some 0) none none (some 3))
      (tab (some 1) none (some 0) (some 3) none), by decide⟩⟩⟩

theorem ws12132345 : menu (1,2) (1,3) (2,3) (4,5) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 3) (some 4) (some 5) (some 1))
      (tab (some 3) none none (some 4) (some 0))
      (tab (some 4) none none (some 0) (some 2))
      (tab (some 5) (some 4) (some 0) none none)
      (tab (some 1) (some 0) (some 2) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 5) (some 4) (some 2))
      (tab (some 3) none (some 4) none (some 0))
      (tab (some 5) (some 4) none (some 0) none)
      (tab (some 4) none (some 0) none (some 1))
      (tab (some 2) (some 0) none (some 1) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 5) (some 4) (some 2))
      (tab (some 3) none (some 4) (some 0) none)
      (tab (some 5) (some 4) none none (some 0))
      (tab (some 4) (some 0) none none (some 1))
      (tab (some 2) none (some 0) (some 1) none), by decide⟩⟩⟩

theorem ws12132434 : menu (1,2) (1,3) (2,4) (3,4) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 4) (some 2) (some 5) (some 1))
      (tab (some 4) none none (some 3) (some 0))
      (tab (some 2) none none (some 0) (some 5))
      (tab (some 5) (some 3) (some 0) none none)
      (tab (some 1) (some 0) (some 5) none none), by decide⟩,
    ⟨tab (tab none (some 3) (some 5) (some 1) (some 2))
      (tab (some 3) none (some 4) none (some 0))
      (tab (some 5) (some 4) none (some 0) none)
      (tab (some 1) none (some 0) none (some 5))
      (tab (some 2) (some 0) none (some 5) none), by decide⟩,
    ⟨tab (tab none (some 3) (some 4) (some 1) (some 2))
      (tab (some 3) none (some 0) (some 5) none)
      (tab (some 4) (some 0) none none (some 5))
      (tab (some 1) (some 5) none none (some 0))
      (tab (some 2) none (some 5) (some 0) none), by decide⟩⟩⟩

theorem ws12132435 : menu (1,2) (1,3) (2,4) (3,5) :=
  ⟨by decide,by decide,by decide,by decide, Or.inl ⟨
    ⟨tab (tab none (some 4) (some 2) (some 5) (some 1))
      (tab (some 4) none none (some 3) (some 0))
      (tab (some 2) none none (some 0) (some 4))
      (tab (some 5) (some 3) (some 0) none none)
      (tab (some 1) (some 0) (some 4) none none), by decide⟩,
    ⟨tab (tab none (some 5) (some 2) (some 3) (some 4))
      (tab (some 5) none (some 4) none (some 0))
      (tab (some 2) (some 4) none (some 0) none)
      (tab (some 3) none (some 0) none (some 1))
      (tab (some 4) (some 0) none (some 1) none), by decide⟩,
    ⟨tab (tab none (some 4) (some 2) (some 5) (some 1))
      (tab (some 4) none (some 0) (some 3) none)
      (tab (some 2) (some 0) none none (some 4))
      (tab (some 5) (some 3) none none (some 0))
      (tab (some 1) none (some 4) (some 0) none), by decide⟩⟩⟩

theorem verified : Cases menu where
  s01010101 := ws01010101
  s01010102 := ws01010102
  s01010112 := ws01010112
  s01010123 := ws01010123
  s01010202 := ws01010202
  s01010203 := ws01010203
  s01010212 := ws01010212
  s01010213 := ws01010213
  s01010223 := ws01010223
  s01010234 := ws01010234
  s01011212 := ws01011212
  s01011213 := ws01011213
  s01011223 := ws01011223
  s01011234 := ws01011234
  s01012323 := ws01012323
  s01012324 := ws01012324
  s01012345 := ws01012345
  s01020304 := ws01020304
  s01020312 := ws01020312
  s01020314 := ws01020314
  s01020345 := ws01020345
  s01021212 := ws01021212
  s01021213 := ws01021213
  s01021234 := ws01021234
  s01021313 := ws01021313
  s01021314 := ws01021314
  s01021323 := ws01021323
  s01021324 := ws01021324
  s01021334 := ws01021334
  s01021345 := ws01021345
  s01023434 := ws01023434
  s01023435 := ws01023435
  s01121212 := ws01121212
  s01121213 := ws01121213
  s01121223 := ws01121223
  s01121234 := ws01121234
  s01121314 := ws01121314
  s01121323 := ws01121323
  s01121324 := ws01121324
  s01121345 := ws01121345
  s01122323 := ws01122323
  s01122324 := ws01122324
  s01122334 := ws01122334
  s01122345 := ws01122345
  s01123434 := ws01123434
  s01123435 := ws01123435
  s01232323 := ws01232323
  s01232324 := ws01232324
  s01232345 := ws01232345
  s01232425 := ws01232425
  s01232434 := ws01232434
  s01232435 := ws01232435
  s12121212 := ws12121212
  s12121213 := ws12121213
  s12121234 := ws12121234
  s12121313 := ws12121313
  s12121314 := ws12121314
  s12121323 := ws12121323
  s12121324 := ws12121324
  s12121334 := ws12121334
  s12121345 := ws12121345
  s12123434 := ws12123434
  s12123435 := ws12123435
  s12131415 := ws12131415
  s12131423 := ws12131423
  s12131425 := ws12131425
  s12132345 := ws12132345
  s12132434 := ws12132434
  s12132435 := ws12132435

theorem palette (z : C) (J : Line) (F : P → Finset C)
    (size : J.card = 4) (small : ∀ p ∈ J, (F p).card ≤ 2) : Positioned menu z J F :=
  coverage verified z J F size small
end EFL13M33Three.Outside.Regular.Leaf.Five

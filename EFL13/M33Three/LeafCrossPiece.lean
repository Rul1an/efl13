module
public import EFL13.M33Three.LeafCrossPaint
@[expose] public section
namespace EFL13M33Three.Cross.Grid

inductive Piece where
  | outer (e : Nat)
  | short (hub : Bool) (p : Nat)

def row (a b : List Nat) (hub : Bool) := if hub then b else a
def direction (f hub : Bool) := if hub then !f else f

def Piece.tag (f : Bool) : Piece → Nat
  | .outer e => e
  | .short hub p => spoke (direction f hub) p

def Ready (base a b : List Nat) : Piece → Prop
  | .outer e => e ∈ base ∧ e < 2048 ∧ ∃ p < 11, e.testBit p = true
  | .short h p => p < 10 ∧ ∀ e ∈ row a b h, ¬ e.testBit p = true

def AtOuter (p : Nat) : Piece → Prop
  | .outer e => e.testBit p = true
  | .short _ q => p = q

def AtHub (a b : List Nat) (h : Bool) : Piece → Prop
  | .outer e => e ∈ row a b h
  | .short k _ => h = k

def Adjacent (a b : List Nat) (u v : Piece) :=
  (∃ p < 11, AtOuter p u ∧ AtOuter p v) ∨ (∃ h, AtHub a b h u ∧ AtHub a b h v)

variable {base a b : List Nat} {u v : Piece} {p : Nat} {h : Bool}

theorem Ready.somewhere (ok : Ready base a b u) : ∃ p < 11, AtOuter p u := by
  cases u with
  | outer e => exact ok.2.2
  | short h p => exact ⟨p,Nat.lt_trans ok.1 (by decide),rfl⟩

theorem Ready.inPile (ok : Ready base a b u) (hp : AtOuter p u) (f : Bool) :
    u.tag f ∈ pile base p := by
  cases u with
  | outer e => exact edgePile ok.1 hp
  | short k q =>
    change p = q at hp
    subst p
    exact spokePile ok.1 _ _

theorem Ready.inArm (ok : Ready base a b u) (hh : AtHub a b h u) (f : Bool) :
    u.tag f ∈ arm (row a b h) (direction f h) := by
  cases u with
  | outer e => exact edgeArm hh _
  | short k q =>
    change h = k at hh
    subst h
    exact spokeArm ok.1 ok.2 _

theorem spoke_eq {p q : Nat} {f g : Bool} (hp : p < 10) (hq : q < 10)
    (e : spoke f p = spoke g q) : f = g ∧ p = q := by
  have sm (r : Nat) (hr : r < 10) : 2^r < 1024 := Nat.pow_lt_pow_right (by decide : 1 < 2) hr
  have first := sm p hp
  have second := sm q hq
  have fg : f = g := by
    unfold spoke at e
    generalize 2^p = x, 2^q = y at e first second
    cases f <;> cases g <;> simp at * <;> omega
  subst g
  have eq := Nat.add_left_cancel e
  refine ⟨rfl,?_⟩
  rcases Nat.lt_trichotomy p q with l|m|r
  · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) l)) eq)
  · exact m
  · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) r)) eq.symm)

theorem Ready.same {f : Bool} (hu : Ready base a b u) (hv : Ready base a b v)
    (e : u.tag f = v.tag f) : u = v := by
  have high (g : Bool) (p : Nat) : 2048 ≤ spoke g p := by
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    cases g <;> decide
  cases u with
  | outer x =>
    cases v with
    | outer y => exact congrArg Piece.outer e
    | short k q =>
      change x = spoke (direction f k) q at e
      exact (Nat.not_le_of_lt hu.2.1 (e.symm ▸ high (direction f k) q : 2048 ≤ x)).elim
  | short h p =>
    cases v with
    | outer y =>
      change spoke (direction f h) p = y at e
      exact (Nat.not_le_of_lt hv.2.1 (e ▸ high (direction f h) p : 2048 ≤ y)).elim
    | short k q =>
      obtain ⟨d,r⟩ := spoke_eq (f := direction f h) (g := direction f k) hu.1 hv.1 e
      have hk : h = k := by cases f <;> cases h <;> cases k <;> simp [direction] at *
      rw [hk,r]

end EFL13M33Three.Cross.Grid

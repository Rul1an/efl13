module
@[expose] public section
namespace EFL13M33Three.Cross

/-- Four bit planes. A bit position selects a colouring, not a point. -/
structure Tint where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Tint.read (i : Nat) (x : Tint) :=
  (x.a.testBit i).toNat + 2 * (x.b.testBit i).toNat +
  4 * (x.c.testBit i).toNat + 8 * (x.d.testBit i).toNat

def Tint.diff (x y : Tint) : Nat :=
  ((x.a ^^^ y.a) ||| (x.b ^^^ y.b)) ||| ((x.c ^^^ y.c) ||| (x.d ^^^ y.d))

theorem Tint.ne {x y : Tint} {i : Nat} (h : (x.diff y).testBit i = true) :
    Tint.read i x ≠ Tint.read i y := by
  simp only [diff,Nat.testBit_or,Nat.testBit_xor] at h
  simp only [read]
  generalize x.a.testBit i = a, x.b.testBit i = b, x.c.testBit i = c, x.d.testBit i = d,
    y.a.testBit i = e, y.b.testBit i = f, y.c.testBit i = g, y.d.testBit i = j at *
  revert h
  revert a b c d e f g j
  decide

def apart (top : Nat) (x : Tint) : List Tint → Nat
  | [] => top
  | y :: ys => x.diff y &&& apart top x ys

def rowsGood (top : Nat) : List Tint → Nat
  | [] => top
  | x :: xs => apart top x xs &&& rowsGood top xs

theorem apartRead {i top : Nat} {x : Tint} {xs : List Tint}
    (h : (apart top x xs).testBit i = true) : Tint.read i x ∉ xs.map (Tint.read i) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [apart,Nat.testBit_and] at h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    simp [Tint.ne a,ih b]

theorem rowsRead {i top : Nat} {xs : List Tint} (h : (rowsGood top xs).testBit i = true) :
    (xs.map (Tint.read i)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [rowsGood,Nat.testBit_and] at h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact List.nodup_cons.mpr ⟨apartRead a,ih b⟩

end EFL13M33Three.Cross

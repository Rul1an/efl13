module
public import EFL13.F3Main
@[expose] public section

/-! Skeleton certificates for Lemma A on thirteen points (Claude, `claude-f2-structuur/LEMMA.md`).

A certificate lists the skeleton lines as bit masks of points and the residual pairs in
removal order. The bound `beta` replaces the matching number `ν(R[Early])` of the paper by
`⌊|early2|/2⌋`, where `early2` are the early neighbours with a residual neighbour that is
also early. A matching of `R[Early]` covers only points of `early2`, so `beta` is at least
the paper's `β` and the check below implies the paper's condition. -/
namespace EFLSK
open Finset EFLF3

structure Cert where
  skel : List ℕ
  order : List (Fin 13 × Fin 13)

def maskSet (m : ℕ) : Finset (Fin 13) := univ.filter (fun x => m.testBit x.val)

/-- The skeleton lines as point sets. -/
def Cert.lines (c : Cert) : Finset (Finset (Fin 13)) := (c.skel.map maskSet).toFinset

/-- `a` and `b` lie on a common skeleton line. -/
def Cert.joined (c : Cert) (a b : Fin 13) : Bool :=
  c.skel.any (fun m => m.testBit a.val && m.testBit b.val)

/-- `{a, b}` is an edge of the residual graph. -/
def Cert.resid (c : Cert) (a b : Fin 13) : Prop := a ≠ b ∧ c.joined a b = false

instance (c : Cert) (a b : Fin 13) : Decidable (c.resid a b) := by unfold Cert.resid; infer_instance

/-- Position of the pair `{a, b}` in the removal order; pairs not listed come last together. -/
def Cert.pos (c : Cert) (a b : Fin 13) : ℕ :=
  c.order.findIdx (fun p => decide ((p.1 = a ∨ p.1 = b) ∧ (p.2 = a ∨ p.2 = b) ∧ p.1 ≠ p.2))

/-- Number of skeleton lines through `x` (an upper bound if a mask is listed twice). -/
def Cert.k (c : Cert) (x : Fin 13) : ℕ := (c.skel.filter (fun m => m.testBit x.val)).length

def Cert.later (c : Cert) (x y : Fin 13) : Finset (Fin 13) :=
  univ.filter (fun u => c.resid x u ∧ c.pos x y ≤ c.pos x u)

def Cert.early (c : Cert) (x y : Fin 13) : Finset (Fin 13) :=
  univ.filter (fun u => c.resid x u ∧ c.pos x u < c.pos x y)

def Cert.early2 (c : Cert) (x y : Fin 13) : Finset (Fin 13) :=
  (c.early x y).filter (fun u => ∃ w ∈ c.early x y, c.resid u w)

/-- Upper bound for the lines through `x` present when the pair line `{x, y}` is removed. -/
def Cert.beta (c : Cert) (x y : Fin 13) : ℕ :=
  c.k x + (c.later x y).card + (c.early2 x y).card / 2

/-- The certificate condition of Lemma A: `β_e(x) + β_e(y) ≤ 14` for every residual edge. -/
def Cert.Check (c : Cert) : Prop := ∀ x y : Fin 13, c.resid x y → c.beta x y + c.beta y x ≤ 14

instance (c : Cert) : Decidable c.Check := by unfold Cert.Check; infer_instance

end EFLSK

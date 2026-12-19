module
public import EFL13.M33Three.QuadNinePaint3
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Stripe3
open EFLOuter (mask mask_injective)
variable {D : Board} {k a b : ℕ} {r : List ℕ}
def pack (D : Board) : List ℕ → ℕ
  | [] => 0
  | m::ms => D.ink m ||| pack D ms
def clashes (D : Board) : List ℕ → ℕ
  | [] => 0
  | m::ms => (D.ink m &&& pack D ms) ||| clashes D ms
def ban (D : Board) (r : List ℕ) :=
  spread D.w (clashes D r) 9 ||| (pack D r >>> (D.w*8))
def useful (D : Board) (r : List ℕ) := full D ^^^ (full D &&& ban D r)

theorem good (h : (useful D r).testBit k = true) :
    (full D).testBit k = true ∧ (ban D r).testBit k = false := by
  rw [useful,Nat.testBit_xor,Nat.testBit_and] at h
  cases a : (full D).testBit k <;> cases b : (ban D r).testBit k <;> simp_all

theorem packed (h : a ∈ r) (y : (D.ink a).testBit k = true) :
    (pack D r).testBit k = true := by
  induction r with
  | nil => contradiction
  | cons m ms ih =>
    rw [pack,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl|t
    · exact Or.inl y
    · exact Or.inr (ih t)

theorem jam (i : a ∈ r) (j : b ∈ r) (ne : a ≠ b)
    (y : (D.ink a).testBit k = true) (z : (D.ink b).testBit k = true) :
    (clashes D r).testBit k = true := by
  induction r with
  | nil => contradiction
  | cons m ms ih =>
    rw [clashes,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true]
    rcases List.mem_cons.mp i with rfl|u <;> rcases List.mem_cons.mp j with rfl|v
    · contradiction
    · exact Or.inl ⟨y,packed v z⟩
    · exact Or.inl ⟨z,packed u y⟩
    · exact Or.inr (ih u v)

theorem rowOK {R : Finset Line} {c : Line → Shade}
    (ls : R.image mask = r.toFinset) (h : (useful D r).testBit k = true)
    (valid : ∀ M ∈ R, lit D k M (c M)) : Fits c 8 R := by
  have both := (good h).2
  rw [ban,Nat.testBit_or,Bool.or_eq_false_iff,Nat.testBit_shiftRight] at both
  have inside (M : Line) (m : M ∈ R) : mask M ∈ r := by
    rw [← List.mem_toFinset,← ls]
    exact mem_image_of_mem _ m
  constructor
  · intro M m N n eq
    by_contra ne
    have q := valid M m
    rw [eq] at q
    have clashBit := jam (inside M m) (inside N n) (fun e => ne (mask_injective e)) q (valid N n)
    have high := (spread_bit (w := D.w) 9).mpr ⟨(c N).val,(c N).isLt,clashBit⟩
    exact Bool.false_ne_true (both.1.symm.trans high)
  · intro M m eq
    have q := valid M m
    rw [eq] at q
    exact Bool.false_ne_true (both.2.symm.trans (packed (inside M m) q))
end Stripe3
end EFL13M33Three.QuadNine

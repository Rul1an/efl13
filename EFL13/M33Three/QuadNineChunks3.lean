module
public import EFL13.M33Three.QuadNineBridge3
public import EFL13.M33Three.QuadNineRows056
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Stripe3
def part (f : Ticket → List Ticket → Bool) : ℕ → List Ticket → Bool
  | 0,_ => true
  | _+1,[] => true
  | n+1,x::xs => f x xs && part f n xs
theorem joinPart (f : Ticket → List Ticket → Bool) (n : ℕ) (xs : List Ticket)
    (a : part f n xs = true) (b : visit f (xs.drop n) = true) : visit f xs = true := by
  induction n generalizing xs with
  | zero => exact b
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [part,Bool.and_eq_true] at a
      rw [visit,Bool.and_eq_true]
      exact ⟨a.1,ih xs a.2 b⟩
namespace K056
def lowRows := rs.take 68
def next (x : Ticket) (tail : List Ticket) :=
  front 2 1 (neighbors x tail) (neighbors x (rs.drop 68)) (full D &&& x.2.2)
def sectionOK (start n : ℕ) := part next n (lowRows.drop start)
def remains (start : ℕ) := visit next (lowRows.drop start)
theorem through (start n : ℕ) (a : sectionOK start n = true) (b : remains (start+n) = true) :
    remains start = true := by
  apply joinPart next n _ a
  rw [List.drop_drop]
  exact b
theorem last : remains 68 = true := by decide +kernel
theorem allOK (h : remains 0 = true) : pass 2 68 rs D = true := by
  change ((rs.drop 68).all (fun v => decide (0 < v.2.1)) && visit next lowRows) = true
  rw [Bool.and_eq_true]
  exact ⟨by decide +kernel,h⟩
end K056
end Stripe3
end EFL13M33Three.QuadNine

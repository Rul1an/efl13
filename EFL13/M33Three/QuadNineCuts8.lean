module
public import EFL13.M33Three.QuadNinePiles8
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Stripe3.Route8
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

def pick (B : Piles) (m z j : ℕ) (x : Ticket) (tail : List Ticket) :=
  flow 3 j (m-j) (slide B j x tail) (z &&& x.2.2)
def part8 (B : Piles) (m z j start n : ℕ) :=
  part (pick B m z j) n ((B j).drop start)
def later8 (B : Piles) (m z j start : ℕ) :=
  visit (pick B m z j) ((B j).drop start)
theorem through8 {B : Piles} {m z j : ℕ} (start n : ℕ)
    (a : part8 B m z j start n = true) (b : later8 B m z j (start+n) = true) :
    later8 B m z j start = true := by
  apply joinPart (pick B m z j) n _ a
  rw [List.drop_drop]
  exact b
theorem done8 {B : Piles} {m z : ℕ}
    (h : ∀ j ∈ maxima 4 4 m, later8 B m z j 0 = true) :
    flow 4 4 m B z = true := by
  rw [flow]
  exact List.all_eq_true.mpr h
end Stripe3.Route8
end EFL13M33Three.QuadNine

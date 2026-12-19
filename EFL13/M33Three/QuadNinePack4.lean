module
public import EFL13.M33Three.QuadNineScan4
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Stripe3
def slab (b cut : ℕ) (rows small : List Ticket) (D : Board) (start n : ℕ) :=
  ((small.drop start).take n).all (shortTest b cut rows D)
def later (b cut : ℕ) (rows small : List Ticket) (D : Board) (start : ℕ) :=
  (small.drop start).all (shortTest b cut rows D)
variable {b cut : ℕ} {rows small : List Ticket} {D : Board}
theorem slabAdd (start n : ℕ)
    (a : slab b cut rows small D start n = true) (h : later b cut rows small D (start+n) = true) :
    later b cut rows small D start = true := by
  unfold later at *
  unfold slab at a
  have eq := List.take_append_drop n (small.drop start)
  have t := congrArg (fun xs : List Ticket => xs.all (shortTest b cut rows D)) eq.symm
  rw [t]
  rw [List.all_append,List.drop_drop,a,h]
  rfl
theorem slabOK (low : (rows.drop cut).all (fun v => 0 < v.2.1) = true)
    (h : later b cut rows small D 0 = true) : pass4 b cut rows small D = true := by
  rw [pass4,Bool.and_eq_true]
  exact ⟨low,h⟩
end Stripe3
end EFL13M33Three.QuadNine

module
public import EFL13.M33Three.QuadNineDouble
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.Twin
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def across (z : ℕ) (x : Ticket) (ys : List Ticket) :=
  let v := z &&& x.2.2
  ys.all fun y => (v &&& y.2.2) != 0 || (x.1 &&& y.1) != 0

def half (z : ℕ) : List Ticket → Bool
  | [] => true
  | x::xs => across z x (x::xs) && half z xs

def test (s : List Ticket) (z cap : ℕ) :=
  if 2 ≤ cap then half z s else
  let cold := s.filter (fun t => t.2.1 == 0)
  half z cold && (cap == 0 || (s.filter (fun t => t.2.1 != 0)).all (fun x => across z x cold))

def verify (W : Board) (s : List Ticket) (cap : ℕ) (q : List ℕ × List ℕ) :=
  let a := record W q.1
  let b := record W q.2
  test (trim a b s) (a.2.2 &&& b.2.2) (cap - (a.2.1 + b.2.1))

variable {z cap : ℕ} {x y : Ticket} {s : List Ticket}
theorem across_ok (h : across z x s = true) (m : y ∈ s) (d : x.1 &&& y.1 = 0) :
    z &&& x.2.2 &&& y.2.2 ≠ 0 := by
  have a := List.all_eq_true.mp h y m
  simpa [d] using a

theorem swap (h : z &&& y.2.2 &&& x.2.2 ≠ 0) : z &&& x.2.2 &&& y.2.2 ≠ 0 := by
  rwa [Nat.and_assoc,Nat.and_comm x.2.2,← Nat.and_assoc]

theorem half_ok (h : half z s = true) (m : x ∈ s) (n : y ∈ s) (d : x.1 &&& y.1 = 0) :
    z &&& x.2.2 &&& y.2.2 ≠ 0 := by
  induction s with
  | nil => simp at m
  | cons a t ih =>
    rw [half,Bool.and_eq_true] at h
    rcases List.mem_cons.mp m with rfl|u
    · exact across_ok h.1 n d
    rcases List.mem_cons.mp n with rfl|v
    · exact swap (across_ok h.1 (List.mem_cons_of_mem _ u) ((Nat.and_comm _ _).trans d))
    exact ih h.2 u v

theorem test_ok (h : test s z cap = true) (m : x ∈ s) (n : y ∈ s)
    (d : x.1 &&& y.1 = 0) (b : x.2.1 + y.2.1 ≤ cap) : z &&& x.2.2 &&& y.2.2 ≠ 0 := by
  unfold test at h
  split at h
  · exact half_ok h m n d
  next small =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.all_eq_true] at h
    by_cases a : x.2.1 = 0
    · have u : x ∈ s.filter (fun t => t.2.1 == 0) := List.mem_filter.mpr ⟨m,beq_iff_eq.mpr a⟩
      by_cases c : y.2.1 = 0
      · exact half_ok h.1 u (List.mem_filter.mpr ⟨n,beq_iff_eq.mpr c⟩) d
      have step := h.2.resolve_left (by omega)
      exact swap (across_ok (step y (List.mem_filter.mpr ⟨n,by simpa using c⟩)) u
        ((Nat.and_comm _ _).trans d))
    have step := h.2.resolve_left (by omega)
    exact across_ok (step x (List.mem_filter.mpr ⟨m,by simpa using a⟩))
      (List.mem_filter.mpr ⟨n,beq_iff_eq.mpr (by omega)⟩) d
end EFL13M33Three.QuadNine.Stripe3.Two.Next.Twin

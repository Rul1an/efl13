module
public import EFL13.M33Three.QuadNineShort4
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Stripe3
def shortTest (b cut : ℕ) (rows : List Ticket) (D : Board) (s : Ticket) :=
  let n := b - s.2.1
  front n (3-n) (neighbors s (rows.take cut)) (neighbors s (rows.drop cut)) (full D &&& s.2.2)
def pass4 (b cut : ℕ) (rows small : List Ticket) (D : Board) :=
  (rows.drop cut).all (fun v => 0 < v.2.1) && small.all (shortTest b cut rows D)

theorem pass4_ok {b cut : ℕ} {rows small : List Ticket} {D : Board} {S : Finset Ticket}
    {s : Ticket} (hb : b ≤ 3) (h : pass4 b cut rows small D = true)
    (size : S.card = 3) (dis : Apart S) (sub : ∀ v ∈ S, v ∈ rows) (i : s ∈ small)
    (off : ∀ v ∈ S, s.1 &&& v.1 = 0) (budget : charge S + s.2.1 ≤ b) :
    Shared S (full D &&& s.2.2) := by
  simp only [pass4,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have t := h.2 s i
  unfold shortTest at t
  apply front_ok (b-s.2.1) (3-(b-s.2.1)) t (by omega) dis _ _ (by omega)
  · intro v m
    have split : v ∈ rows.take cut ++ rows.drop cut := by rw [List.take_append_drop];exact sub v m
    rcases List.mem_append.mp split with l|r
    · exact Or.inl (List.mem_filter.mpr ⟨l,beq_iff_eq.mpr (off _ m)⟩)
    · exact Or.inr (List.mem_filter.mpr ⟨r,beq_iff_eq.mpr (off _ m)⟩)
  · exact fun _ m => h.1 _ (List.mem_filter.mp m).1
end Stripe3
end EFL13M33Three.QuadNine

module
public import EFL13.M33Three.QuadNineColdGrid
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family)
open EFLOuter (mask img digit emb img_mask mask_injective sortL)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Next
def pool (roots : List ℕ) (D : Board) :=
  (((allRows 3).filter (fun r => r.all (allowed roots))).map (record D)).reverse

def square (D : Board) (long short : List Ticket) (limit : ℕ) (q : List ℕ × List ℕ) :=
  let a := record D q.1
  let b := record D q.2
  let live := a.2.2 &&& b.2.2
  let ys := trim a b short
  let ys0 := ys.filter fun v => v.2.1 == 0
  (trim a b long).all fun x =>
    let z := live &&& x.2.2
    let spent := b.2.1 + x.2.1
    decide (limit < spent) || (if spent == limit then ys0 else ys).all fun y =>
      (x.1 &&& y.1) != 0 || (z &&& y.2.2) != 0

variable {W : Board} {a b x y : Ticket} {limit : ℕ} {long short : List Ticket}
theorem hit {q : List ℕ × List ℕ}
    (h : square W long short limit q = true) (m : x ∈ long) (n : y ∈ short)
    (ax : (record W q.1).1 &&& x.1 = 0) (bx : (record W q.2).1 &&& x.1 = 0)
    (ay : (record W q.1).1 &&& y.1 = 0) (byy : (record W q.2).1 &&& y.1 = 0)
    (xy : x.1 &&& y.1 = 0) (budget : (record W q.2).2.1 + x.2.1 + y.2.1 ≤ limit) :
    ∃ k, (record W q.1).2.2.testBit k = true ∧ (record W q.2).2.2.testBit k = true ∧
        x.2.2.testBit k = true ∧ y.2.2.testBit k = true := by
  let ys := trim (record W q.1) (record W q.2) short
  have a1 : x ∈ trim (record W q.1) (record W q.2) long :=
    List.mem_filter.mpr ⟨m,by simp [ax,bx]⟩
  have a2 : y ∈ ys := List.mem_filter.mpr ⟨n,by simp [ay,byy]⟩
  have chk := List.all_eq_true.mp h x a1
  simp only [Bool.or_eq_true,decide_eq_true_eq] at chk
  have lo : ¬limit < (record W q.2).2.1 + x.2.1 := by omega
  have pick : y ∈ (if (record W q.2).2.1 + x.2.1 == limit then ys.filter (fun v => v.2.1 == 0) else ys) := by
    split
    next t =>
      rw [beq_iff_eq] at t
      exact List.mem_filter.mpr ⟨a2,beq_iff_eq.mpr (by omega)⟩
    · exact a2
  have z := List.all_eq_true.mp (chk.resolve_left lo) y pick
  simp [xy] at z
  by_contra! no
  apply z
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_and,Bool.and_eq_true,Nat.zero_testBit,Bool.false_eq_true,iff_false]
  rintro ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩
  exact no k ha hb hc hd
end Next
end EFL13M33Three.QuadNine.Stripe3.Two

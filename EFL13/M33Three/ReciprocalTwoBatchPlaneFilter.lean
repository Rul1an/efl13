module
public import EFL13.M33Three.ReciprocalTwoBatchPlanes
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4
open Finset LL
open Walk10.Batch (combine low high)
open EFLOuter (img)
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

def marked (a i : ℕ) (v : Pick) : Bool :=
  v.1.bad[i]?.any fun p => img v.2 a == p.1 || img v.2 a == p.2
def conflict (V : Deck) (a b i : ℕ) := plane (marked a i) V &&& plane (marked b i) V
def blocked (V : Deck) (a b : ℕ) :=
  conflict V a b 0 ||| conflict V a b 1 ||| conflict V a b 2 ||| conflict V a b 3
def stamp (V : Deck) (r : Word) : ℕ :=
  match r with
  | [a,b] => rainbow V r &&& ((2^V.length-1) ^^^ blocked V a b)
  | _ => rainbow V r

def sane (v : Pick) : Bool :=
  decide (v.1.bad.length ≤ 4) && v.1.bad.all fun p => p.1 != p.2

theorem absent {V : Deck} {k a b : ℕ} (h : k < V.length)
    (u : (blocked V a b).testBit k = false) {i : ℕ} (s : i < 4) :
    ¬ (marked a i V[k] = true ∧ marked b i V[k] = true) := by
  simp only [blocked,conflict,Nat.testBit_or,Nat.testBit_and,readAt _ h] at u
  intro t
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
    simp [t.1,t.2] at u

theorem clean {V : Deck} {k a b : ℕ} (h : k < V.length) (g : sane V[k] = true)
    (u : (blocked V a b).testBit k = false) :
    clear V[k].1.bad [img V[k].2 a, img V[k].2 b] = true := by
  simp only [sane,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,bne_iff_ne] at g
  apply List.all_eq_true.mpr
  intro p m
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  intro f
  rw [Bool.and_eq_true,List.contains_iff_mem,List.contains_iff_mem] at f
  obtain ⟨i,hi,t⟩ := List.getElem_of_mem m
  apply absent h u (Nat.lt_of_lt_of_le hi g.1)
  simp only [marked,List.getElem?_eq_getElem hi,t,Option.any_some,Bool.or_eq_true,beq_iff_eq]
  have ne := g.2 p m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at f
  rcases f with ⟨x|x,y|y⟩
  · exact (ne (x.trans y.symm)).elim
  · exact ⟨Or.inl x.symm,Or.inr y.symm⟩
  · exact ⟨Or.inr y.symm,Or.inl x.symm⟩
  exact (ne (x.trans y.symm)).elim

theorem passRow {V : Deck} {k : ℕ} {r : Word} (h : k < V.length)
    (g : sane V[k] = true) (u : (stamp V r).testBit k = true) :
    testRow V[k].1.chip V[k].1.bad (r.map (img V[k].2)) r.length = true := by
  have split : (rainbow V r).testBit k = true ∧
      (r.length != 2 || clear V[k].1.bad (r.map (img V[k].2))) = true := by
    match r with
    | [] => exact ⟨u,by simp⟩
    | [_] => exact ⟨u,by simp⟩
    | _::_::_::_ => exact ⟨u,by simp⟩
    | [a,b] =>
      rw [stamp,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_xor] at u
      have off : (blocked V a b).testBit k = false := by
        have bit : (2^V.length-1).testBit k = true := by
          simp [Nat.testBit_two_pow_sub_one,h]
        simpa [bit] using u.2
      exact ⟨u.1,Bool.or_eq_true_iff.mpr (.inr (clean h g off))⟩
  have good := paints h split.1
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,by simp⟩,split.2⟩
  simp only [List.all_eq_true,List.forall_mem_map,Bool.and_eq_true,bne_iff_ne,
    Bool.or_eq_true,beq_iff_eq]
  intro a m
  exact ⟨(good a m).1,fun b n => ((good a m).2 b n).imp_left (congrArg _)⟩

end EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4

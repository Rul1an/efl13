module
public import EFL13.M33Three.ReciprocalPairHits
public import EFL13.M33Three.ReciprocalPairVector
public import EFL13.M33Three.ReciprocalPairSweep
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few
open Batch
set_option maxHeartbeats 3200000
def flags (w : ℕ) (Z : List Card10) := pack (w+1) (fun _ => 2^w) Z
theorem flagsOK (w : ℕ) {Z : List Card10} {j : ℕ} (hj : j < Z.length) :
    (flags w Z).testBit ((w+1)*j+w) = true := by
  unfold flags
  induction Z generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    cases j with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,pack,Batch.low _ _ (by omega : w < w+1)]
      simp
    | succ j =>
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm ((w+1)*j),Nat.add_assoc,pack,Batch.high]
      exact ih (by simpa using hj)

def runAll (D : Stripe3.Board) (X Y : List Rep) (n : ℕ) :=
  let Z := Y.map (cardOf D)
  let f := flags D.w Z
  decide (Z.length ≤ 2^n) &&
    X.all (fun r => twoFlags D.w Z (vector D r Z n) &&& f == f)

theorem runAllOK {D : Stripe3.Board} {X Y : List Rep} {n : ℕ}
    (ok : runAll D X Y n = true) : ∀ r ∈ X, ∀ s ∈ Y, hits D r s := by
  intro r mr s ms
  unfold runAll at ok
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
  let Z := Y.map (cardOf D)
  have size : Z.length ≤ 2^n := of_decide_eq_true len
  have mem : cardOf D s ∈ Z := List.mem_map.mpr ⟨s,ms,rfl⟩
  obtain ⟨j,hj,atJ⟩ := vectorOK (r := r) size mem
  have eq := congrArg (fun u : ℕ => u.testBit ((D.w+1)*j+D.w))
    (beq_iff_eq.mp (List.all_eq_true.mp all r mr))
  rw [Nat.testBit_and,flagsOK D.w hj,Bool.and_true] at eq
  obtain ⟨i,hi,l,hl,ne,a,b⟩ := twoFlags_sound hj eq
  exact ⟨i,hi,l,hl,ne,atJ i hi a,atJ l hl b⟩

end EFL13M33Three.QuadNine.Walk10.Few

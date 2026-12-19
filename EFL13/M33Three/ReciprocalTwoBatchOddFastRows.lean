module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables
open OddThree.OrbitRows
open EFLOuter (gen)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- Only descend on an include branch if the chosen edge avoids the whole prefix. -/
def masked : Rep → ℕ → ℕ → Layer
  | _, 0, _ => [[]]
  | [], _+1, _ => []
  | x :: xs, k+1, used =>
    (if used &&& x == 0 then (masked xs k (used ||| x)).map (x :: ·) else []) ++
      masked xs (k+1) used
termination_by structural es _ _ => es

private def clean (used : ℕ) (t : Rep) := t.all fun n => used &&& n == 0

private theorem cleanOr (a b : ℕ) :
    (fun t => clean a t && clean b t) = clean (a ||| b) := by
  funext t
  apply Bool.eq_iff_iff.mpr
  simp only [clean,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,
    Nat.and_or_distrib_right,Nat.or_eq_zero_iff]
  exact ⟨fun h n m => ⟨h.1 n m,h.2 n m⟩,fun h => ⟨fun n m => (h n m).1,fun n m => (h n m).2⟩⟩

private theorem maskedEq (es : Rep) (k u : ℕ) :
    masked es k u = (EFLSlots.matches k es).filter (clean u) := by
  induction es generalizing k u with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [masked,EFLSlots.matches,List.filter_append,List.filter_map]
      split
      next h =>
          have eq : (clean u ∘ (x :: ·)) = clean u := by
            funext t
            simp only [Function.comp_apply,clean,List.all_cons,h,Bool.true_and]
          rw [eq,List.filter_filter,ih k (u ||| x),ih (k+1) u]
          exact congrArg (fun f => ((EFLSlots.matches k xs).filter f).map (x :: ·) ++
            (EFLSlots.matches (k+1) xs).filter (clean u)) (cleanOr u x).symm
      next h =>
          have eq (ts : Layer) : ts.filter (clean u ∘ (x :: ·)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro t _
            simp only [Function.comp_apply,clean,List.all_cons,Bool.and_eq_true]
            exact fun bad => h bad.1
          rw [eq,List.map_nil,ih (k+1) u]

def fastRows (r : Rep) (n : ℕ) := masked (gen r 9 2 511) n 0

theorem fastRowsEq (r : Rep) (n : ℕ) : fastRows r n = rows r n := by
  unfold fastRows rows
  rw [maskedEq]
  apply List.filter_eq_self.mpr
  intro t _
  simp [clean]

theorem slowJumps {r : Rep} {heads : Layer} {n : ℕ} {cs : List ℕ}
    (h : jumps r heads (fastRows r n) cs = true) :
    jumps r heads (rows r n) cs = true := by
  rwa [fastRowsEq] at h

end EFL13M33Three.QuadNine.OddFour.Tables

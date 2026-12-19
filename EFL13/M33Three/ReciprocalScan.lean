module
public import EFL13.M33Three.ReciprocalBatch
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Batch
set_option maxHeartbeats 3200000
def scan (d n : ℕ) (Z : List Card10) : ℕ → List Card10 → Bool
  | 0,_ => true
  | _+1,[] => true
  | k+1,x::xs => fast d n [x] (x::xs) Z && scan d n Z k xs

theorem portion {d n : ℕ} {Z : List Card10} (k : ℕ) (xs : List Card10)
    (h : scan d n Z k xs = true) (next : Cover (xs.drop k) (xs.drop k) Z) :
    Cover xs xs Z := by
  induction k generalizing xs with
  | zero => exact next
  | succ k ih =>
    cases xs with
    | nil => exact next
    | cons x xs =>
      rw [scan,Bool.and_eq_true] at h
      have first := fastOK h.1
      have rest := ih xs h.2 next
      intro a m b v c t ab ac bc
      rcases List.mem_cons.mp m with rfl|u
      · exact first a (by simp) b v c t ab ac bc
      rcases List.mem_cons.mp v with rfl|w
      · rw [Nat.and_comm a.2 b.2]
        exact first b (by simp) a (List.mem_cons_of_mem _ u) c t (by rwa [Nat.and_comm]) bc ac
      exact rest a u b w c t ab ac bc

theorem extend {d n : ℕ} {Z : List Card10} (X : List Card10) (i k : ℕ)
    (h : scan d n Z k (X.drop i) = true)
    (next : Cover (X.drop (i+k)) (X.drop (i+k)) Z) :
    Cover (X.drop i) (X.drop i) Z := by
  apply portion k _ h
  rw [List.drop_drop]
  exact next

theorem last {X Z : List Card10} {i : ℕ} (h : X.length ≤ i) :
    Cover (X.drop i) (X.drop i) Z := by
  intro a m
  rw [List.drop_eq_nil_of_le h] at m
  simp at m
end EFL13M33Three.QuadNine.Walk10.Batch

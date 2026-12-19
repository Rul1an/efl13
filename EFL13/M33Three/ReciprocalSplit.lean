module
public import EFL13.M33Three.ReciprocalSwitch
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Batch
set_option maxHeartbeats 3200000
theorem rectangle {p d n : ℕ} {Y Z : List Card10} (X : List Card10) (i k : ℕ)
    (test : quick p d n ((X.drop i).take k) Y Z = true)
    (next : Cover (X.drop (i+k)) Y Z) : Cover (X.drop i) Y Z := by
  intro a ha b hb c hc ab ac bc
  have split := List.take_append_drop k (X.drop i)
  rw [← split,List.drop_drop] at ha
  rcases List.mem_append.mp ha with m|m
  · exact quickOK test a m b hb c hc ab ac bc
  · exact next a m b hb c hc ab ac bc
theorem rectLast {X Y Z : List Card10} {i : ℕ} (h : X.length ≤ i) :
    Cover (X.drop i) Y Z := by
  intro a m
  rw [List.drop_eq_nil_of_le h] at m
  simp at m
def triangle (p d n : ℕ) (Z : List Card10) : ℕ → List Card10 → Bool
  | 0,_ => true
  | _+1,[] => true
  | k+1,x::xs => quick p d n [x] (x::xs) Z && triangle p d n Z k xs

theorem trianglePart {p d n : ℕ} {Z : List Card10} (k : ℕ) (xs : List Card10)
    (h : triangle p d n Z k xs = true) (next : Cover (xs.drop k) (xs.drop k) Z) :
    Cover xs xs Z := by
  induction k generalizing xs with
  | zero => exact next
  | succ k ih =>
    cases xs with
    | nil => exact next
    | cons x xs =>
      rw [triangle,Bool.and_eq_true] at h
      have first := quickOK h.1
      have rest := ih xs h.2 next
      intro a m b v c t ab ac bc
      rcases List.mem_cons.mp m with rfl|u
      · exact first a (by simp) b v c t ab ac bc
      rcases List.mem_cons.mp v with rfl|w
      · rw [Nat.and_comm a.2 b.2]
        exact first b (by simp) a (List.mem_cons_of_mem _ u) c t (by rwa [Nat.and_comm]) bc ac
      exact rest a u b w c t ab ac bc

theorem triangleExtend {p d n : ℕ} {Z : List Card10} (X : List Card10) (i k : ℕ)
    (h : triangle p d n Z k (X.drop i) = true)
    (next : Cover (X.drop (i+k)) (X.drop (i+k)) Z) :
    Cover (X.drop i) (X.drop i) Z := by
  apply trianglePart k _ h
  rw [List.drop_drop]
  exact next

theorem triangleLast {X Z : List Card10} {i : ℕ} (h : X.length ≤ i) :
    Cover (X.drop i) (X.drop i) Z := by
  intro a m
  rw [List.drop_eq_nil_of_le h] at m
  simp at m
end EFL13M33Three.QuadNine.Walk10.Batch

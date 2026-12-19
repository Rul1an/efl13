module
public import EFL13.M33Three.ReciprocalBroadcast
public import EFL13.M33Three.ReciprocalSplit
public import EFL13.M33Three.ReciprocalMedian
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Batch.Wide
set_option maxHeartbeats 3200000
theorem rectangle {share : Bool} {p d n : ℕ} {Y Z : List Card10} (X : List Card10) (i k : ℕ)
    (test : screen share p d n ((X.drop i).take k) Y Z = true)
    (next : Cover (X.drop (i+k)) Y Z) : Cover (X.drop i) Y Z := by
  intro a ha b hb c hc ab ac bc
  have split := List.take_append_drop k (X.drop i)
  rw [← split,List.drop_drop] at ha
  rcases List.mem_append.mp ha with m|m
  · exact screenOK test a m b hb c hc ab ac bc
  · exact next a m b hb c hc ab ac bc
def triangle (share : Bool) (p d n : ℕ) (Z : List Card10) : ℕ → List Card10 → Bool
  | 0,_ => true
  | _+1,[] => true
  | k+1,x::xs => screen share p d n [x] (x::xs) Z && triangle share p d n Z k xs

theorem trianglePart {share : Bool} {p d n : ℕ} {Z : List Card10} (k : ℕ) (xs : List Card10)
    (h : triangle share p d n Z k xs = true) (next : Cover (xs.drop k) (xs.drop k) Z) :
    Cover xs xs Z := by
  induction k generalizing xs with
  | zero => exact next
  | succ k ih =>
    cases xs with
    | nil => exact next
    | cons x xs =>
      rw [triangle,Bool.and_eq_true] at h
      have first := screenOK h.1
      have rest := ih xs h.2 next
      intro a m b v c t ab ac bc
      rcases List.mem_cons.mp m with rfl|u
      · exact first a (by simp) b v c t ab ac bc
      rcases List.mem_cons.mp v with rfl|w
      · rw [Nat.and_comm a.2 b.2]
        exact first b (by simp) a (List.mem_cons_of_mem _ u) c t (by rwa [Nat.and_comm]) bc ac
      exact rest a u b w c t ab ac bc

theorem triangleExtend {share : Bool} {p d n : ℕ} {Z : List Card10} (X : List Card10) (i k : ℕ)
    (h : triangle share p d n Z k (X.drop i) = true)
    (next : Cover (X.drop (i+k)) (X.drop (i+k)) Z) :
    Cover (X.drop i) (X.drop i) Z := by
  apply trianglePart k _ h
  rw [List.drop_drop]
  exact next

theorem median {share : Bool} {p d n : ℕ} (X : List Card10) (i k : ℕ)
    (test : screen share p d n ((X.drop i).take k) (X.take (i+k)) (X.drop i) = true)
    (next : Cover X (X.drop (i+k)) (X.drop (i+k))) :
    Cover X (X.drop i) (X.drop i) := by
  have mid := screenOK test
  have split (b : Card10) (m : b ∈ X.drop i) :
      b ∈ (X.drop i).take k ∨ b ∈ X.drop (i+k) := by
    rw [← List.take_append_drop k (X.drop i),List.drop_drop] at m
    exact List.mem_append.mp m
  have left (b : Card10) (m : b ∈ (X.drop i).take k) : b ∈ X.take (i+k) := by
    rw [List.take_add]
    exact List.mem_append_right _ m
  intro a ha b hb c hc
  change joined a b c
  rw [← List.take_append_drop (i+k) X] at ha
  rcases List.mem_append.mp ha with l|r
  · rcases split b hb with u|u
    · exact swap12 (mid b u a l c hc)
    rcases split c hc with v|v
    · exact swap23 (swap12 (mid c v a l b hb))
    · exact next a (List.mem_of_mem_take l) b u c v
  · rcases split b hb with u|u
    · rcases split c hc with v|v
      · exact swap12 (swap23 (mid b u c (left c v) a (by
          rw [← List.drop_drop] at r
          exact List.mem_of_mem_drop r)))
      · exact swap12 (next b (List.mem_of_mem_drop hb) a r c v)
    · exact swap23 (swap12 (next c (List.mem_of_mem_drop hc) a r b u))
end EFL13M33Three.QuadNine.Walk10.Batch.Wide

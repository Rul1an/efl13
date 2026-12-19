module
public import EFL13.M33Three.ReciprocalSwitch
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Batch
set_option maxHeartbeats 3200000
def joined (a b c : Card10) := a.1 &&& b.1 = 0 → a.1 &&& c.1 = 0 →
    b.1 &&& c.1 = 0 → a.2 &&& b.2 &&& c.2 ≠ 0

theorem swap12 {a b c : Card10} (h : joined b a c) : joined a b c := by
  intro ab ac bc
  rw [Nat.and_comm a.2 b.2]
  exact h (by rwa [Nat.and_comm]) bc ac

theorem swap23 {a b c : Card10} (h : joined a c b) : joined a b c := by
  intro ab ac bc
  rw [Nat.and_assoc,Nat.and_comm b.2 c.2,← Nat.and_assoc]
  exact h ac ab (by rwa [Nat.and_comm])

theorem median {p d n : ℕ} (X : List Card10) (i k : ℕ)
    (test : quick p d n ((X.drop i).take k) (X.take (i+k)) (X.drop i) = true)
    (next : Cover X (X.drop (i+k)) (X.drop (i+k))) :
    Cover X (X.drop i) (X.drop i) := by
  have mid := quickOK test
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
theorem medianLast {X : List Card10} {i : ℕ} (h : X.length ≤ i) :
    Cover X (X.drop i) (X.drop i) := by
  intro _ _ b m
  rw [List.drop_eq_nil_of_le h] at m
  simp at m
end EFL13M33Three.QuadNine.Walk10.Batch

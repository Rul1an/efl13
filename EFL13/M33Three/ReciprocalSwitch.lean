module
public import EFL13.M33Three.ReciprocalCarry
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Batch
set_option maxHeartbeats 3200000
def uniform (h n : ℕ) (Z : List Card10) (u : ℕ) :=
  let flags := pack (h+1) (fun _ => 2^h) Z
  sweep h Z (tile (h+1) u n) &&& flags == flags
def quick (h d n : ℕ) (X Y Z : List Card10) :=
  decide (Z.length ≤ 2^n) &&
    X.all (fun a => Y.all (fun b => a.1 &&& b.1 != 0 ||
      uniform h n Z (a.2 &&& b.2) || matrix d n Z a b))

theorem uniformOK {h n : ℕ} {Z : List Card10} {u : ℕ} (size : Z.length ≤ 2^n)
    (test : uniform h n Z u = true) {c : Card10} (hc : c ∈ Z) : u &&& c.2 ≠ 0 := by
  obtain ⟨j,l,flag,out⟩ := sweepSound h hc
  have eq := congrArg (fun x : ℕ => x.testBit ((h+1)*j+h)) (beq_iff_eq.mp test)
  rw [Nat.testBit_and,flag,Bool.and_true] at eq
  obtain ⟨i,hi,t,v⟩ := out _ eq
  rw [tile_bit _ (by omega : i < h+1) (l.trans_le size)] at t
  intro z
  have b := congrArg (fun x : ℕ => x.testBit i) z
  simp [Nat.testBit_and,t,v] at b

theorem quickOK {h d n : ℕ} {X Y Z : List Card10}
    (test : quick h d n X Y Z = true) : Cover X Y Z := by
  intro a ha b hb c hc ab ac bc
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp test
  have t := List.all_eq_true.mp (List.all_eq_true.mp all a ha) b hb
  simp only [ab,bne_self_eq_false,Bool.false_or,Bool.or_eq_true] at t
  rcases t with u|m
  · exact uniformOK (of_decide_eq_true len) u hc
  · have one : fast d n [a] [b] Z = true := by simp [fast,len,m]
    exact fastOK one a (by simp) b (by simp) c hc ab ac bc
end EFL13M33Three.QuadNine.Walk10.Batch

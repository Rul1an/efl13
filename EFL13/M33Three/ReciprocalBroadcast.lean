module
public import EFL13.M33Three.ReciprocalRepeat
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Batch
set_option maxHeartbeats 3200000
def fill (share : Bool) (h n : ℕ) (Z : List Card10) (a b : Card10) :=
  if share then tile (h+1) a.2 n &&& tile (h+1) b.2 n
  else repeatBits h (a.2 &&& b.2) Z
def testFill (share : Bool) (h n : ℕ) (Z : List Card10) (a b : Card10) :=
  let flags := pack (h+1) (fun _ => 2^h) Z
  sweep h Z (fill share h n Z a b) &&& flags == flags
def screen (share : Bool) (h d n : ℕ) (X Y Z : List Card10) :=
  decide (Z.length ≤ 2^n) &&
    X.all (fun a => Y.all (fun b => a.1 &&& b.1 != 0 ||
      testFill share h n Z a b || matrix d n Z a b))

theorem fillBit (share : Bool) (a b : Card10) {Z : List Card10} {h n i j : ℕ}
    (hi : i < h) (hj : j < Z.length) (size : Z.length ≤ 2^n) :
    (fill share h n Z a b).testBit ((h+1)*j+i) = (a.2 &&& b.2).testBit i := by
  cases share
  · exact repeatBit _ hi hj
  have t := hj.trans_le size
  have lt : i < h+1 := by omega
  simp only [fill,ite_true,Nat.testBit_and,tile_bit _ lt t]

theorem testFillOK {share : Bool} {h n : ℕ} {Z : List Card10} {a b : Card10}
    (size : Z.length ≤ 2^n) (test : testFill share h n Z a b = true)
    {c : Card10} (hc : c ∈ Z) : a.2 &&& b.2 &&& c.2 ≠ 0 := by
  obtain ⟨j,l,flag,out⟩ := sweepSound h hc
  have eq := congrArg (fun x : ℕ => x.testBit ((h+1)*j+h)) (beq_iff_eq.mp test)
  rw [Nat.testBit_and,flag,Bool.and_true] at eq
  obtain ⟨i,hi,t,v⟩ := out _ eq
  rw [fillBit share a b hi l size] at t
  intro z
  have q := congrArg (fun x : ℕ => x.testBit i) z
  rw [Nat.testBit_and,t,v] at q
  simp at q

theorem screenOK {share : Bool} {h d n : ℕ} {X Y Z : List Card10}
    (test : screen share h d n X Y Z = true) : Cover X Y Z := by
  intro a ha b hb c hc ab ac bc
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp test
  have t := List.all_eq_true.mp (List.all_eq_true.mp all a ha) b hb
  simp only [ab,bne_self_eq_false,Bool.false_or,Bool.or_eq_true] at t
  rcases t with u|m
  · exact testFillOK (of_decide_eq_true len) u hc
  · have one : fast d n [a] [b] Z = true := by simp [fast,len,m]
    exact fastOK one a (by simp) b (by simp) c hc ab ac bc
end EFL13M33Three.QuadNine.Walk10.Batch

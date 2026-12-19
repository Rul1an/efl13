module
public import EFL13.M33Three.ReciprocalWords
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Batch
set_option maxHeartbeats 3200000
def matrix (d n : ℕ) (Z : List Card10) (a b : Card10) :=
  let w := 2^d
  let hit := tile w (a.1 ||| b.1) n &&& pack w Prod.fst Z
  let useful := tile w (a.2 &&& b.2) n &&& pack w Prod.snd Z
  let ones := pack w (fun _ => 1) Z
  collapse d (hit ||| useful) &&& ones == ones
def fast (d n : ℕ) (X Y Z : List Card10) :=
  decide (Z.length ≤ 2^n) &&
    X.all (fun a => Y.all (fun b => a.1 &&& b.1 != 0 || matrix d n Z a b))

theorem fastOK {d n : ℕ} {X Y Z : List Card10}
    (h : fast d n X Y Z = true) : Cover X Y Z := by
  intro a ha b hb c hc ab ac bc no
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp h
  have t := List.all_eq_true.mp (List.all_eq_true.mp all a ha) b hb
  simp only [ab,bne_self_eq_false,Bool.false_or,matrix,beq_iff_eq] at t
  obtain ⟨j,hj,bits⟩ := position hc (2^d)
  have size := hj.trans_le (of_decide_eq_true len)
  have flag : (pack (2^d) (fun _ => 1) Z).testBit (2^d*j) = true := by
    simpa using bits (fun _ => 1) 0 (Nat.two_pow_pos _)
  have eq := congrArg (fun u : ℕ => u.testBit (2^d*j)) t
  rw [Nat.testBit_and,flag,Bool.and_true] at eq
  obtain ⟨i,hi,e⟩ := extract eq
  rw [Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,bits _ i hi,bits _ i hi,
    tile_bit _ hi size,tile_bit _ hi size] at e
  have z : ((a.1 ||| b.1) &&& c.1).testBit i = false := by
    have u := congrArg (fun z : ℕ => z.testBit i) ac
    have v := congrArg (fun z : ℕ => z.testBit i) bc
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit] at u v ⊢
    cases t : c.1.testBit i <;> simp_all only [Bool.and_false,Bool.and_true,Bool.false_or]
  rw [Nat.testBit_and] at z
  rw [z,Bool.false_or,← Nat.testBit_and,no] at e
  simp at e
end EFL13M33Three.QuadNine.Walk10.Batch

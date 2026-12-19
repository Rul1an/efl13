module
public import EFL13.M33Three.ReciprocalTwoBatchThreeCover
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few
open EFL13Geometry Finset Outside Batch EFLOuter
set_option maxHeartbeats 5400000

theorem gridBit {w i j v p : ℕ} {B : List Card10}
    (hj : j < B.length) (hi : i < w) (hv : v < 2^w)
    (sparse : p &&& pack w (fun _ => 1) B = p)
    (hit : (v*p).testBit (w*j+i) = true) :
    p.testBit (w*j) = true ∧ v.testBit i = true := by
  induction B generalizing j p with
  | nil => simp at hj
  | cons c S ih =>
    have big : 1 < 2^w := Nat.one_lt_two_pow (by omega)
    have e := congrArg (fun y => y % (2^w)) sparse
    simp only [Nat.and_mod_two_pow,modPack w c S (fun _ => 1) big] at e
    have le : p % 2^w ≤ 1 := by
      exact e.symm.le.trans Nat.and_le_right
    have lim : v * (p % 2^w) < 2^w := (Nat.mul_le_mul_left v le).trans_lt (by simpa using hv)
    have step : v*p = v*(p % 2^w)+2^w*(v*(p / 2^w)) := by
      rw [Nat.mul_left_comm (2^w) v,← Nat.mul_add,Nat.mod_add_div]
    rw [step] at hit
    cases j with
    | zero =>
      simp only [Nat.mul_zero,Nat.zero_add] at hit ⊢
      have z := congrArg (fun y : ℕ => y.testBit i)
        (Nat.add_mul_mod_self_left (v*(p%2^w)) (2^w) (v*(p/2^w)))
      rw [Nat.mod_eq_of_lt lim] at z
      simp only [Nat.testBit_mod_two_pow,hi,decide_true,Bool.true_and] at z
      rw [z] at hit
      have one : p % 2^w = 1 := by
        by_contra no
        simp [show p % 2^w = 0 by omega] at hit
      rw [one,Nat.mul_one] at hit
      have tr := congrArg (fun y : ℕ => y.testBit 0) one
      rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega : 0 < w),Bool.true_and] at tr
      exact ⟨tr.trans (by decide),hit⟩
    | succ j =>
      have d := congrArg (fun y => y / (2^w)) sparse
      simp only [Nat.and_div_two_pow,divPack] at d
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm (w*j),Nat.add_assoc,Nat.add_comm w,
        Nat.testBit_add,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt lim,Nat.zero_add] at hit
      obtain ⟨u,z⟩ := ih (by simpa using hj) d hit
      rw [Nat.testBit_div_two_pow] at u
      rw [Nat.mul_add,Nat.mul_one]
      exact ⟨u,z⟩

end EFL13M33Three.QuadNine.Walk10.Few

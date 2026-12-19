module
public import EFL13.M33Three.ReciprocalTwoBatchGridBit
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few
open EFL13Geometry Finset Outside Batch EFLOuter
set_option maxHeartbeats 5400000

def oneGrid (B : List Card10) := pack (B.length+1) (fun _ => 1) B

def pickGrid (w i : ℕ) (B : List Card10) :=
  pack (B.length+1) (fun z => z.2 &&& (z.1 >>> (w*i))) B

def squared (B : List Card10) (p : ℕ) :=
  let n := B.length
  let step := pack n (fun _ => 1) B
  let v := ((p * step) >>> (n*(n-1))) % (2^n)
  if ((v * step) &&& oneGrid B) == p then v * p else 0

def planeGrid (w k : ℕ) (B : List Card10) : ℕ → ℕ
  | 0 => 0
  | i+1 => squared B ((pickGrid w i B >>> k) &&& oneGrid B) ||| planeGrid w k B i

def checkGrid (D : Stripe3.Board) (R : List Rep) :=
  let B := R.map (cardOf D)
  let planes := (List.range D.w).map (fun k => (k,planeGrid D.w k B 9))
  let target := pack (B.length+1) (fun _ => 2^B.length - 1) B
  decide (D.w ≤ B.length) && R.all (fun r => combine333 (possible D r) planes == target)

theorem gridDiag {B : List Card10} {j i w v : ℕ} (hj : j < B.length) (hi : i < w)
    (hv : v < 2^w) :
    (v * pack w (fun _ => 1) B).testBit (w*j+i) = v.testBit i := by
  induction B generalizing j with
  | nil => simp at hj
  | cons c S ih =>
    have e := Nat.mod_add_div (pack w (fun _ => 1) (c::S)) (2^w)
    rw [divPack,modPack w c S (fun _ => 1) (Nat.one_lt_two_pow (by omega))] at e
    rw [← e,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm v (2^w)]
    cases j with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add]
      have h := congrArg (fun y : ℕ => y.testBit i)
        (Nat.add_mul_mod_self_left v (2^w) (v * pack w (fun _ => 1) S))
      rw [Nat.mod_eq_of_lt hv] at h
      simpa only [Nat.testBit_mod_two_pow,hi,decide_true,Bool.true_and] using h
    | succ j =>
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm (w*j),Nat.add_assoc,Nat.add_comm w,
        Nat.testBit_add,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hv,Nat.zero_add]
      exact ih (by simpa using hj)

theorem squareHit {B : List Card10} {j l p : ℕ} (hj : j < B.length) (hl : l < B.length)
    (h : (squared B p).testBit ((B.length+1)*j+l) = true) :
    p.testBit ((B.length+1)*j) = true ∧ p.testBit ((B.length+1)*l) = true := by
  let n := B.length
  let step := pack n (fun _ => 1) B
  let v := ((p * step) >>> (n*(n-1))) % (2^n)
  have lim : v < 2^B.length := Nat.mod_lt _ (Nat.two_pow_pos _)
  have ok : (v * step) &&& oneGrid B = p := by
    by_contra no
    change (if ((v*step) &&& oneGrid B) == p then v*p else 0).testBit _ = true at h
    simp [no] at h
  have sm : p &&& oneGrid B = p := by
    calc
      _ = ((v*step) &&& oneGrid B) &&& oneGrid B := by rw [ok]
      _ = p := by rw [Nat.and_assoc,Nat.and_self,ok]
  have hit : (v*p).testBit ((B.length+1)*j+l) = true := by
    change (if ((v*step) &&& oneGrid B) == p then v*p else 0).testBit _ = true at h
    simpa only [ok,BEq.rfl,ite_true] using h
  have b : v < 2^(B.length+1) := by rw [pow_succ]; omega
  obtain ⟨i,u⟩ := gridBit hj (by omega : l < B.length+1) b sm hit
  refine ⟨i,?_⟩
  rw [← ok,Nat.testBit_and]
  have flag : (oneGrid B).testBit ((B.length+1)*l) = true := by
    have e := gridDiag hl (show 0 < B.length+1 by omega)
      (Nat.one_lt_two_pow (by omega : B.length+1 ≠ 0))
    simpa [oneGrid] using e
  have diag : (v*step).testBit ((B.length+1)*l) = true := by
    rw [Nat.add_mul,Nat.one_mul]
    exact (gridDiag hl hl lim).trans u
  rw [diag,flag]
  rfl
end EFL13M33Three.QuadNine.Walk10.Few

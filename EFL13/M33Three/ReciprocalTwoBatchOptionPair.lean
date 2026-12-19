module
public import EFL13.M33Three.ReciprocalPairAll
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few.Options
open Batch
set_option maxHeartbeats 5600000

namespace EflAux0301
def tick (h : ℕ) (Z : List Card10) (p : ℕ) :=
  let m := pack (h+1) (fun _ => 2^h-1) Z
  (p &&& m) + m

end EflAux0301
open EflAux0301 (tick)
private theorem parts (h : ℕ) (a : Card10) (Z : List Card10) (p : ℕ) :
    tick h (a::Z) p / 2^(h+1) = tick h Z (p / 2^(h+1)) ∧
    tick h (a::Z) p % 2^(h+1) = p % 2^h + (2^h-1) := by
  let f : Card10 → ℕ := fun _ => 2^h-1
  have pos := Nat.two_pow_pos h
  have eq := pow_succ (2 : ℕ) h
  have lt : 2^h-1 < 2^(h+1) := by omega
  have v := modPack (h+1) a Z f lt
  have u : (p &&& pack (h+1) f (a::Z)) % 2^(h+1) = p % 2^h := by
    rw [Nat.and_mod_two_pow,v]
    change p % 2^(h+1) &&& (2^h-1) = p % 2^h
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))]
  have sm : p % 2^h + f a < 2^(h+1) := by
    have := Nat.mod_lt p pos
    dsimp [f]
    omega
  change ((p &&& pack (h+1) f (a::Z)) + pack (h+1) f (a::Z)) / 2^(h+1) =
    (p / 2^(h+1) &&& pack (h+1) f Z) + pack (h+1) f Z ∧
    ((p &&& pack (h+1) f (a::Z)) + pack (h+1) f (a::Z)) % 2^(h+1) =
      p % 2^h + f a
  constructor
  · rw [Nat.add_div (Nat.two_pow_pos _),u,v,ite_eq_right (not_le.mpr sm),
      Nat.add_zero,Nat.and_div_two_pow,divPack]
  · rw [Nat.add_mod,u,v,Nat.mod_eq_of_lt sm]

namespace EflAux0301
theorem lane {h : ℕ} {Z : List Card10} {j : ℕ} (hj : j < Z.length) (p : ℕ) :
    ∃ v : ℕ, (∀ i, v.testBit i = (decide (i < h) && p.testBit ((h+1)*j+i))) ∧
      ∀ i ≤ h, (tick h Z p).testBit ((h+1)*j+i) = (v + (2^h-1)).testBit i := by
  induction Z generalizing j p with
  | nil => simp at hj
  | cons a xs ih =>
    cases j with
    | zero =>
      refine ⟨p % 2^h,fun i => ?_,fun i hi => ?_⟩
      · simp [Nat.testBit_mod_two_pow]
      have eq := congrArg (fun x : ℕ => x.testBit i) (parts h a xs p).2
      simpa [Nat.testBit_mod_two_pow,show i < h+1 by omega] using eq
    | succ j =>
      obtain ⟨v,u,t⟩ := ih (j:=j) (by simpa using hj) (p / 2^(h+1))
      refine ⟨v,fun i => ?_,fun i hi => ?_⟩
      · rw [u,Nat.testBit_div_two_pow,Nat.mul_add,Nat.mul_one,Nat.add_right_comm]
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm ((h+1)*j),Nat.add_assoc,Nat.add_comm (h+1),
        Nat.testBit_add,(parts h a xs p).1,t i hi]

end EflAux0301
open EflAux0301 (lane)
private theorem one {h : ℕ} {Z : List Card10} {p j : ℕ} (hj : j < Z.length)
    (ok : (tick h Z p).testBit ((h+1)*j+h) = true) :
    ∃ i < h, p.testBit ((h+1)*j+i) = true := by
  obtain ⟨v,b,t⟩ := lane (h:=h) hj p
  by_contra! empty
  have zero : v = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < h
    · simp [b i, hi, empty i hi]
    simp [b i,hi]
  have lt : 2^h-1 < 2^h := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  rw [t h le_rfl,zero,Nat.zero_add,Nat.testBit_lt_two_pow lt] at ok
  contradiction


def joint (w v : ℕ) := v &&& (v >>> w) &&& (2^w-1)

def paired (w : ℕ) (u v t : Rep → ℕ) (X Y : List Rep) (n : ℕ) :=
  let Z := X.map (fun r => (0,joint w (v r)))
  let f := flags w Z
  let lane := pack (w+1) Prod.snd Z
  decide (Z.length ≤ 2^n) &&
    (X.all fun r => ((u r ||| (u r >>> w)) &&& (2^w-1)) == (2^w-1)) &&
    Y.all (fun r => tick w Z (tile (w+1) (joint w (t r)) n &&& lane) &&& f == f)

theorem pairedOK {w n : ℕ} {u v t : Rep → ℕ} {X Y : List Rep}
    (ok : paired w u v t X Y n = true)
    {r s b : Rep} (mr : r ∈ X) (ms : s ∈ X) (mb : b ∈ Y) :
    ∃ k, (u r).testBit k = true ∧ (v s).testBit k = true ∧ (t b).testBit k = true := by
  let Z : List Card10 := X.map (fun r => (0,joint w (v r)))
  unfold paired at ok
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨bound,cover⟩ := Bool.and_eq_true_iff.mp len
  have size : Z.length ≤ 2^n := of_decide_eq_true bound
  have mem : (0,joint w (v s)) ∈ Z := List.mem_map.mpr ⟨s,ms,rfl⟩
  obtain ⟨j,hj,pos⟩ := position mem (w+1)
  have eq := congrArg (fun q : ℕ => q.testBit ((w+1)*j+w))
    (beq_iff_eq.mp (List.all_eq_true.mp all b mb))
  rw [Nat.testBit_and,flagsOK w hj,Bool.and_true] at eq
  obtain ⟨i,hi,hit⟩ := one hj eq
  have lt : i < w+1 := by omega
  rw [Nat.testBit_and,tile_bit _ lt (hj.trans_le size),pos _ _ lt] at hit
  simp only [Nat.testBit_and,joint,Nat.testBit_shiftRight,Bool.and_eq_true] at hit
  have cases' := congrArg (fun q : ℕ => q.testBit i)
    (beq_iff_eq.mp (List.all_eq_true.mp cover r mr))
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one,decide_eq_true hi,Bool.and_true,Bool.or_eq_true] at cases'
  rcases cases' with a|a
  · exact ⟨i,a,hit.2.1.1,hit.1.1.1⟩
  · exact ⟨w+i,a,hit.2.1.2,hit.1.1.2⟩

end EFL13M33Three.QuadNine.Walk10.Few.Options

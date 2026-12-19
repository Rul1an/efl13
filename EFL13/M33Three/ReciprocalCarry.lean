module
public import EFL13.M33Three.ReciprocalBatch
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Batch
set_option maxHeartbeats 3200000
def sweep (h : ℕ) (Z : List Card10) (p : ℕ) :=
  (p &&& pack (h+1) (fun c => c.2 % 2^h) Z) + pack (h+1) (fun _ => 2^h-1) Z

theorem divPack (w : ℕ) (a : Card10) (Z : List Card10) (f : Card10 → ℕ) :
    pack w f (a::Z) / 2^w = pack w f Z := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two_pow,Nat.add_comm,pack,high]

theorem modPack (w : ℕ) (a : Card10) (Z : List Card10) (f : Card10 → ℕ) (lt : f a < 2^w) :
    pack w f (a::Z) % 2^w = f a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases e : i < w
  · simp [e,pack,low _ _ e]
  · have := lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt e))
    simp [e,Nat.testBit_lt_two_pow this]

theorem sweepParts (h : ℕ) (a : Card10) (Z : List Card10) (p : ℕ) :
    sweep h (a::Z) p / 2^(h+1) = sweep h Z (p / 2^(h+1)) ∧
    sweep h (a::Z) p % 2^(h+1) = (p % 2^(h+1) &&& (a.2 % 2^h)) + (2^h-1) := by
  let f : Card10 → ℕ := fun c => c.2 % 2^h
  let g : Card10 → ℕ := fun _ => 2^h-1
  have pos := Nat.two_pow_pos h
  have fl : f a < 2^h := Nat.mod_lt _ pos
  have gl : g a < 2^h := Nat.sub_lt pos (by decide)
  have bound : 2^h ≤ 2^(h+1) := by rw [pow_succ];omega
  have u := modPack (h+1) a Z f (fl.trans_le bound)
  have v := modPack (h+1) a Z g (gl.trans_le bound)
  have sm : (p % 2^(h+1) &&& f a) + g a < 2^(h+1) := by
    have := Nat.and_le_right (n := p % 2^(h+1)) (m := f a)
    have eq := pow_succ (2 : ℕ) h
    omega
  change ((p &&& pack (h+1) f (a::Z)) + pack (h+1) g (a::Z)) / 2^(h+1) =
    (p / 2^(h+1) &&& pack (h+1) f Z) + pack (h+1) g Z ∧
    ((p &&& pack (h+1) f (a::Z)) + pack (h+1) g (a::Z)) % 2^(h+1) =
    (p % 2^(h+1) &&& f a) + g a
  constructor
  · rw [Nat.add_div (Nat.two_pow_pos _),Nat.and_mod_two_pow,u,v,ite_eq_right (not_le.mpr sm),
      Nat.add_zero,Nat.and_div_two_pow,divPack,divPack]
  · rw [Nat.add_mod,Nat.and_mod_two_pow,u,v,Nat.mod_eq_of_lt sm]

theorem sweepSound (h : ℕ) {Z : List Card10} {c : Card10} (hc : c ∈ Z) :
    ∃ j < Z.length, (pack (h+1) (fun _ => 2^h) Z).testBit ((h+1)*j+h) = true ∧ ∀ p : ℕ, (sweep h Z p).testBit ((h+1)*j+h) = true →
      ∃ i < h, p.testBit ((h+1)*j+i) = true ∧ c.2.testBit i = true := by
  induction Z with
  | nil => simp at hc
  | cons a xs ih =>
    rcases List.mem_cons.mp hc with rfl|m
    · refine ⟨0,by simp,by simp [pack,low _ _ (by omega : h < h+1)],?_⟩
      simp only [Nat.mul_zero,Nat.zero_add]
      intro p hit
      by_contra! empty
      have zero : (p % 2^(h+1) &&& c.2 % 2^h) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases e : i < h
        · have u : i < h+1 := by omega
          cases t : p.testBit i
          · simp [Nat.testBit_and,t]
          · simp [Nat.testBit_and,e,u,t,empty i e t]
        · simp [Nat.testBit_and,e]
      have q := congrArg (fun x : ℕ => x.testBit h) (sweepParts h c xs p).2
      have lt : 2^h-1 < 2^h := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
      simp [zero,Nat.testBit_lt_two_pow lt,hit] at q
    obtain ⟨j,hj,flag,b⟩ := ih m
    refine ⟨j+1,by simpa,?_,?_⟩
    · rw [Nat.mul_add,Nat.mul_one,Nat.add_comm ((h+1)*j),Nat.add_assoc,pack,high]
      exact flag
    intro p hit
    rw [Nat.mul_add,Nat.mul_one,Nat.add_comm ((h+1)*j),Nat.add_assoc,Nat.add_comm (h+1),
      Nat.testBit_add,(sweepParts h a xs p).1] at hit
    obtain ⟨i,l,q,v⟩ := b _ hit
    refine ⟨i,l,?_,v⟩
    rw [Nat.testBit_div_two_pow] at q
    rw [Nat.mul_add,Nat.mul_one,Nat.add_right_comm]
    exact q
end EFL13M33Three.QuadNine.Walk10.Batch

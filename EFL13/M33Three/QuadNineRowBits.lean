module
public import EFL13.M33Three.QuadNineNineDirect
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
namespace Bits
def stamp (r : Rep) := r.foldr (fun m z => (1 <<< m) ||| z) 0
def down (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, c => (1 <<< c) ||| down m n ((c-1) &&& m)
def shadows (s : Rep) := s.foldr (fun m z => down m 16 m ||| z) 0
def pairs : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000100000001000101160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000001000000010001011600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000100000001000101160000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000001000000010001011600000000000000000000000000000001000000000000000100000001000101160000000000000001000000010001011600000001000101160001011601161668
theorem pair_bits : ∀ i j : Fin 13, i ≠ j →
    pairs.testBit (2^i.val + 2^j.val) = true ∧
    (2^i.val + 2^j.val : ℕ).testBit i.val = true ∧
    (2^i.val + 2^j.val : ℕ).testBit j.val = true := by decide +kernel

theorem single {c j : ℕ} (h : (1 <<< c : ℕ).testBit j = true) : j = c := by
  simp only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
  exact h.symm

theorem stamp_sound {s : Rep} {j : ℕ} (h : (stamp s).testBit j = true) : j ∈ s := by
  induction s with
  | nil => simp [stamp] at h
  | cons x xs ih =>
    change ((1 <<< x) ||| stamp xs).testBit j = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    exact List.mem_cons.mpr (h.imp single ih)

theorem down_sound {m n c j : ℕ} (sub : c &&& m = c)
    (h : (down m n c).testBit j = true) : j &&& m = j := by
  induction n generalizing c with
  | zero => simp [down] at h
  | succ n ih =>
    rw [down,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hit|rest
    · exact (single hit).symm ▸ sub
    · exact ih (by rw [Nat.and_assoc,Nat.and_self]) rest

theorem on {j m i : ℕ} (sub : j &&& m = j) (bit : j.testBit i = true) : m.testBit i = true := by
  have b := congrArg (fun z : ℕ => z.testBit i) sub
  simpa [Nat.testBit_and,bit] using b

theorem shadows_sound {s : Rep} {j : ℕ} (h : (shadows s).testBit j = true) :
    ∃ m ∈ s, j &&& m = j := by
  induction s with
  | nil => simp [shadows] at h
  | cons x xs ih =>
    change (down x 16 x ||| shadows xs).testBit j = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hit|rest
    · exact ⟨x,List.mem_cons_self,down_sound (Nat.and_self _) hit⟩
    obtain ⟨m,hm,sub⟩ := ih rest
    exact ⟨m,List.mem_cons_of_mem _ hm,sub⟩

end Bits
end EFL13M33Three.QuadNine.NineRows

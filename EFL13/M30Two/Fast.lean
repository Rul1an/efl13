module
public import EFL13.M30Two.GroupTree
@[expose] public section
namespace EFLM30Two.Pivot
open EFLM30Two EFLMask Finset
def few (m : Nat) := ([0,1,2,4,8,16,32,64,128,256,512,1024,2048,4096] : List Nat).contains m
private theorem small_table (i : Fin 8192) : few i = decide ((decode 13 i).card ≤ 1) := by
  let tiny := (∅ : Finset (Fin 13)) :: (List.finRange 13).map (fun x => ({x} : Finset (Fin 13)))
  have values : tiny.map mask = [0,1,2,4,8,16,32,64,128,256,512,1024,2048,4096] := by decide +kernel
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  constructor
  · intro hm
    have mem : i.val ∈ tiny.map mask := by rw [values];exact List.contains_iff_mem.mp hm
    obtain ⟨L,hL,hEq⟩ := List.mem_map.mp mem
    rw [← hEq,decode_mask]
    rcases List.mem_cons.mp hL with e | e
    · simp [e]
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp e;simp
  · intro h
    apply List.contains_iff_mem.mpr
    rw [← values]
    apply List.mem_map.mpr
    refine ⟨decode 13 i,?_,mask_decode i.isLt⟩
    by_cases empty : decode 13 i = ∅
    · exact List.mem_cons.mpr (.inl empty)
    · have sz : (decode 13 i).card = 1 := by have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty);omega
      obtain ⟨x,hx⟩ := card_eq_one.mp sz
      exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨x,List.mem_finRange _,hx.symm⟩))
def common (m n : Nat) := (m &&& n) % 8192
theorem common_decode (m n : Nat) : decode 13 (common m n) = decode 13 m ∩ decode 13 n := by
  ext i
  change i ∈ (univ.filter (fun a : Fin 13 => ((m &&& n) % 2^13).testBit a.val)) ↔ i ∈ decode 13 m ∩ decode 13 n
  simp [decode]
  rw [Nat.testBit_mod_two_pow (m &&& n) 13 i.val, Nat.testBit_and]
  simp [i.isLt]
theorem fast_valid (m n : Nat) : few (common m n) = decide (((decode 13 m) ∩ (decode 13 n)).card ≤ 1) := by
  rw [← common_decode]
  exact small_table ⟨_,Nat.mod_lt _ (by decide : 0 < 8192)⟩
def fastNext (m : Nat) (p : List Nat) := p.filter (fun n => few (common m n))
theorem next_eq (m : Nat) (p : List Nat) : next m p = fastNext m p := by
  simp only [next,fastNext,fast_valid]
def fastVerify : Nat → List Nat → List Nat → Cert → Bool
  | 0,_,_,_ => false
  | _+1,s,p,.leaf c => rowsOK [(s++p,c)]
  | d+1,s,p,.fork x y cs => decide (x≠y) && !(s.any (fits x y)) &&
      aligned (fun m c => fastVerify d (m::s) (fastNext m p) c) (p.filter (fits x y)) cs
theorem agree (d : Nat) (s p : List Nat) (c : Cert) : verify d s p c = fastVerify d s p c := by
  induction d generalizing s p c with
  | zero => rfl
  | succ d ih =>
    cases c with
    | leaf => rfl
    | fork => simp only [verify,fastVerify,ih,next_eq]
theorem fastSound (d : Nat) (s p : List Nat) (c : Cert) (ok : fastVerify d s p c = true) : State s p :=
  sound _ _ _ _ ((agree d s p c).trans ok)
end EFLM30Two.Pivot

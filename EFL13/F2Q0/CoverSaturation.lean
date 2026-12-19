module
public import EFL13.F2Q0.CoverOptions
@[expose] public section

namespace EFLF2Q0
open Finset

private theorem bit_fold (xs : List Nat) (i : Nat) :
    (xs.foldr (fun j s => (1 <<< j) ||| s) 0).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    rw [List.foldr_cons,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private theorem add_sound {a z : Nat} (h : (lookupAdd a).testBit z = true) :
    z < 16 ∧ a &&& (15 <<< (4*(z/4))) = 0 ∧ a &&& (4369 <<< (z%4)) = 0 := by
  unfold lookupAdd at h
  have hh := (bit_fold _ _).mp h
  simpa only [List.mem_filter,List.mem_range,Bool.and_eq_true,beq_iff_eq] using hh

private theorem row_bit : ∀ i j v : Coord,
    ((15 : Nat) <<< (4*((4*i.val+j.val)/4))).testBit (4*i.val+v.val) = true := by
  decide +kernel

private theorem col_bit : ∀ i j u : Coord,
    ((4369 : Nat) <<< ((4*i.val+j.val)%4)).testBit (4*u.val+j.val) = true := by
  decide +kernel

private theorem zero_and_forbids {a b n : Nat} (hz : a &&& b = 0) (hb : b.testBit n = true) :
    a.testBit n ≠ true := by
  intro ha
  have bits := congrArg (fun m => Nat.testBit m n) hz
  simp [ha,hb] at bits

private theorem add_forbids_row {a : Nat} {i j : Coord}
    (h : (lookupAdd a).testBit (4*i.val+j.val) = true) (v : Coord) :
    ¬ a.testBit (4*i.val+v.val) = true :=
  zero_and_forbids (add_sound h).2.1 (row_bit i j v)

private theorem add_forbids_col {a : Nat} {i j : Coord}
    (h : (lookupAdd a).testBit (4*i.val+j.val) = true) (u : Coord) :
    ¬ a.testBit (4*u.val+j.val) = true :=
  zero_and_forbids (add_sound h).2.2 (col_bit i j u)

private theorem layer_cover_of_add {T : Finset Ticket} (h : MaximalLatin T) {i j k : Coord}
    (hadd : (lookupAdd (layerMask T k)).testBit (4*i.val+j.val) = true) :
    ∃ s : Coord, (layerMask T s).testBit (4*i.val+j.val) = true := by
  rcases layerMask_saturated h i j k with cell | ⟨v,hv⟩ | ⟨u,hu⟩
  · exact cell
  · exact False.elim (add_forbids_row hadd v hv)
  · exact False.elim (add_forbids_col hadd u hu)

theorem normalized_lookupSaturated {T : Finset Ticket} (h : MaximalLatin T) {d : Nat}
    (hd : d ≤ 4) (diag0 : layer T 0 = diag d) :
    lookupSaturated d (layerMask T 1) (layerMask T 2) (layerMask T 3) = true := by
  unfold lookupSaturated
  rw [beq_iff_eq,← normalized_lookupDiag hd diag0]
  apply Nat.eq_of_testBit_eq
  intro n
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,Nat.zero_testBit]
  cases ha : (lookupAdd (layerMask T 0)).testBit n || (lookupAdd (layerMask T 1)).testBit n ||
      (lookupAdd (layerMask T 2)).testBit n || (lookupAdd (layerMask T 3)).testBit n
  · rfl
  · rw [Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true] at ha
    obtain ⟨k,hk⟩ : ∃ k : Coord, (lookupAdd (layerMask T k)).testBit n = true := by
      rcases ha with ((a|b)|c)|d
      · exact ⟨0,a⟩
      · exact ⟨1,b⟩
      · exact ⟨2,c⟩
      · exact ⟨3,d⟩
    have low := (add_sound hk).1
    let p := cellCode.symm ⟨n,low⟩
    have ep : 4*p.1.val+p.2.val = n := by
      have hp := congrArg Fin.val (cellCode.apply_symm_apply ⟨n,low⟩)
      change p.2.val + 4*p.1.val = n at hp
      omega
    obtain ⟨s,hs⟩ := layer_cover_of_add h (ep.symm ▸ hk)
    rw [ep] at hs
    have used : ((layerMask T 0).testBit n || (layerMask T 1).testBit n ||
        (layerMask T 2).testBit n || (layerMask T 3).testBit n) = true := by
      rw [Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true]
      fin_cases s
      · exact Or.inl (Or.inl (Or.inl hs))
      · exact Or.inl (Or.inl (Or.inr hs))
      · exact Or.inl (Or.inr hs)
      · exact Or.inr hs
    have allSet : (65535 : Nat).testBit n = true := by
      change (2^16-1).testBit n = true
      rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      exact low
    rw [used,allSet]
    rfl

end EFLF2Q0

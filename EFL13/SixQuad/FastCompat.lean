module
public import EFL13.SixQuad.FastNF
public import Mathlib.Data.Finset.Powerset
@[expose] public section

namespace EFLLeeg15.FastNF

def countBits (m : Nat) : Nat := ((List.finRange 13).filter fun x => m.testBit x.val).length

theorem countBits_card (m : Nat) : (ofMask m).card = countBits m := by
  let xs := (List.finRange 13).filter fun x => m.testBit x.val
  have hx : xs.toFinset = ofMask m := by
    ext x
    simp [xs, mem_ofMask]
  rw [← hx, List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange _))]
  rfl

theorem ofMask_and (a b : Nat) : ofMask (a &&& b) = ofMask a ∩ ofMask b := by
  ext x
  simp [mem_ofMask]

def caseMask (a b : Nat) : Nat :=
  let af := countBits (a &&& 31)
  let bf := countBits (b &&& 31)
  let ab := countBits (a &&& b)
  caseKey (max af bf) (min af bf) ab (decide (ab = 1 ∧ countBits ((a &&& b) &&& 31) = ab))

theorem caseMask_eq (a b : Nat) : caseMask a b = geval F0 (ofMask a) (ofMask b) := by
  simp only [caseMask, geval, F0, ← countBits_card, ofMask_and]
  congr 1
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨hl, hr⟩ := of_decide_eq_true h
    apply decide_eq_true
    refine ⟨hl, Finset.inter_eq_left.mp ?_⟩
    exact Finset.eq_of_subset_of_card_le Finset.inter_subset_left (Nat.le_of_eq hr.symm)
  · intro h
    obtain ⟨hl, hr⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨hl, congrArg Finset.card (Finset.inter_eq_left.mpr hr)⟩

def pairMask (k a b : Nat) : Bool := decide (countBits (a &&& b) ≤ 1 ∧ k ≤ caseMask a b)

def tripleMask (k : Nat) : List Nat → Bool
  | [a, b, c] => pairMask k a b && pairMask k a c && pairMask k b c
  | _ => false

theorem tripleMask_eq (k : Nat) (qs : List Nat) :
    tripleMask k qs = compat k (qs.map ofMask) := by
  match qs with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl
  | [a,b,c] =>
    apply Bool.eq_iff_iff.mpr
    simp only [tripleMask, pairMask, caseMask_eq, ← countBits_card, ofMask_and, List.map_cons,
      List.map_nil, compat, Bool.and_eq_true, decide_eq_true_eq]
    tauto

theorem sublistsLen_map (f : α → β) (n : Nat) (xs : List α) :
    (xs.map f).sublistsLen n = (xs.sublistsLen n).map (List.map f) := by
  induction xs generalizing n with
  | nil => cases n <;> simp
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.map_cons, List.sublistsLen_succ_cons, List.map_append, ih, List.map_map]
      rfl

theorem batch_sound (k : Nat) (bs cands : List Nat) (ws : List (Nat × List Nat))
    (h : allPairs (check bs) ((cands.sublistsLen 3).filter (tripleMask k)) ws = true) :
    allPairs (witOK bs) (((cands.map ofMask).sublistsLen 3).filter (compat k)) ws = true := by
  rw [sublistsLen_map, List.filter_map]
  simpa only [Function.comp_def, ← tripleMask_eq] using all_sound h

end EFLLeeg15.FastNF

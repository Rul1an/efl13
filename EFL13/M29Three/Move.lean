module
public import EFL13.M30Two.Transport
@[expose] public section
namespace EFLM29Three.Move
open Finset EFL13Geometry EFL13Completion EFLRestColours EFLMask EFL13RankSixCatalogue EFLM30Two.Transport
def dig (word : Nat) (i : Fin 13) : Fin 13 := ⟨((word >>> (4*i.val))%16)%13,Nat.mod_lt _ (by decide)⟩
def invOK (p q : Nat) := (List.finRange 13).all (fun i => dig q (dig p i) == i && dig p (dig q i) == i)
def perm (p q : Nat) (ok : invOK p q = true) : Equiv.Perm (Fin 13) where
  toFun := dig p
  invFun := dig q
  left_inv i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_finRange _))).1
  right_inv i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_finRange _))).2
def rename (p m : Nat) : Nat := (List.finRange 13).foldr
  (fun x z => if m.testBit x.val then (1 <<< (dig p x).val) ||| z else z) 0
private theorem fold_spec (p m : Nat) (xs : List (Fin 13)) (y : Fin 13) :
    (xs.foldr (fun x z => if m.testBit x.val then (1 <<< (dig p x).val) ||| z else z) 0).testBit y.val = true ↔
      ∃ x ∈ xs, m.testBit x.val = true ∧ dig p x = y := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldr_cons]
    by_cases h : m.testBit a.val = true
    · rw [ite_eq_left h,Nat.testBit_or,Bool.or_eq_true,ih]
      change (EFLM22Eleven.bit _).testBit _ = true ∨ _ ↔ _
      rw [EFLM22Eleven.bit_test]
      constructor
      · rintro (eq | ⟨x,hx,b,e⟩)
        · exact ⟨a,List.mem_cons_self ..,h,Fin.ext eq⟩
        · exact ⟨x,List.mem_cons_of_mem _ hx,b,e⟩
      · rintro ⟨x,hx,b,e⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .inl (congrArg Fin.val e)
        · exact .inr ⟨x,hx,b,e⟩
    · simp [h,ih]
theorem decoded {p q : Nat} (ok : invOK p q = true) (m : Nat) :
    (decode 13 m).map (perm p q ok).toEmbedding = decode 13 (rename p m) := by
  ext i
  simp only [decode,mem_map,mem_filter,mem_univ,true_and,rename,fold_spec,List.mem_finRange]
  rfl
def stable (p : Nat) (ms : List Nat) := ms.all (fun m => ms.contains (rename p m))
theorem raw_move {p q : Nat} (ok : invOK p q = true) (s : List Nat) :
    permFamily (perm p q ok) (rawFamily s) = rawFamily (s.map (rename p)) := by
  ext L
  simp only [permFamily,mem_image,EFLM30Two.mem_raw,List.mem_map]
  constructor
  · rintro ⟨N,⟨m,hm,rfl⟩,rfl⟩
    exact ⟨_,⟨m,hm,rfl⟩,(decoded ok m).symm⟩
  · rintro ⟨_,⟨m,hm,rfl⟩,rfl⟩
    exact ⟨_,⟨m,hm,rfl⟩,decoded ok _⟩

theorem transfer {p q : Nat} {s dst : List Nat} (iv : invOK p q = true)
    (test : (s.map (rename p)).toFinset = dst.toFinset) (good : Sol dst) : Sol s := by
  apply lift (perm p q iv) _ good
  change permFamily _ (rawFamily s) = rawFamily dst
  rw [raw_move]
  ext L
  simp only [EFLM30Two.mem_raw,← List.mem_toFinset,test]
end EFLM29Three.Move

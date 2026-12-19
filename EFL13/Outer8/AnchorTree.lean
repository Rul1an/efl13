module
public import EFL13.Outer8.FirstSeen
@[expose] public section
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace EFLOuter8
open Finset EFLMask
abbrev History := List (Nat × Nat)
def compatible (m d : Nat) (past : History) := past.all (fun e => d == 0 || d != e.2 || (m &&& e.1) == 0)
def nextDigits (m top : Nat) (past : History) :=
  (if 3 ≤ (decode 8 m).card then [0] else List.range (min 6 (top+2))).filter (fun d => compatible m d past)
def keyLeaves : List Nat → Nat → History → Nat → Nat → List Nat
  | [],_,_,v,_ => [v]
  | m::ms,hi,past,v,pow => (nextDigits m hi past).flatMap (fun d =>
      keyLeaves ms (max hi d) ((m,d)::past) (v+pow*d) (6*pow))

theorem keyLeaves_complete (s : List Nat) (k : Nat → Digit) (fixed : ∀ m ∈ s, 3 ≤ (decode 8 m).card → k m = 0)
    (compatibleKey : ∀ m ∈ s, ∀ n ∈ s, m ≠ n → k m ≠ 0 → k m = k n → m &&& n = 0)
    (nd : s.Nodup) (hi v pow : Nat) (past : History)
    (valid : Restricted hi (s.map k))
    (ok : ∀ m ∈ s, compatible m (k m).val past = true) :
    v+pow*pack s k ∈ keyLeaves s hi past v pow := by
  induction s generalizing hi v pow past with
  | nil => simp [pack,keyLeaves]
  | cons m ms ih =>
    obtain ⟨step,tail⟩ := valid
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    have old := ok m (List.mem_cons_self ..)
    have digit : (k m).val ∈ nextDigits m hi past := by
      apply List.mem_filter.mpr
      refine ⟨?_,old⟩
      split
      next big => simp [fixed m (List.mem_cons_self ..) big]
      next => exact List.mem_range.mpr (lt_min (k m).isLt (by omega))
    have validPast (n) (hn : n ∈ ms) : compatible n (k n).val ((m,(k m).val)::past) = true := by
      have prior := ok n (List.mem_cons_of_mem _ hn)
      have ne : n ≠ m := fun e => fresh (e ▸ hn)
      have test : (k n).val = 0 ∨ (k n).val ≠ (k m).val ∨ n &&& m = 0 := by
        by_cases z : k n = 0
        · exact .inl (by simp [z])
        by_cases eq : k n = k m
        · exact .inr (.inr (compatibleKey n (List.mem_cons_of_mem _ hn) m (List.mem_cons_self ..) ne z eq))
        · exact .inr (.inl (fun h => eq (Fin.ext h)))
      simp only [compatible,List.all_cons,Bool.and_eq_true] at prior ⊢
      refine ⟨?_,prior⟩
      simpa [Bool.or_eq_true,or_assoc] using test
    have done := ih (fun n hn => fixed n (List.mem_cons_of_mem _ hn))
      (fun a ha b hb => compatibleKey a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      unique _ (v+pow*(k m).val) (6*pow) _ tail validPast
    apply List.mem_flatMap.mpr
    refine ⟨_,digit,?_⟩
    convert done using 1 <;> simp [pack] <;> ring
end EFLOuter8

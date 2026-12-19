module
public import EFL13.Outer8.EnvelopeCover
@[expose] public section
namespace EFLFreeBox
open EFLOuter8 Finset EFLMask EFLRestColours EFLK8ColourScan EFL13Completion
def Legal (except : Nat) (s : List Nat) (k : Nat → Digit) : Prop :=
  (∀ m ∈ s, m ≠ except → 3 ≤ (decode 8 m).card → k m = 0) ∧
  ∀ m ∈ s, ∀ n ∈ s, m ≠ n → k m ≠ 0 → k m = k n → m &&& n = 0

def possible (except : Nat) (past : History) (m : Nat) (a : Fin 5) : Bool :=
  decide (m = except ∨ (decode 8 m).card < 3) && past.all (fun e =>
    if e.1=m then decide (a.val+1=e.2) else (a.val+1 != e.2 || (m &&& e.1)==0))
def superLine (except : Nat) (past : History) (m : Nat) : LL.Line :=
  top m ∪ ((univ : Finset (Fin 5)).filter (fun a => EFLFreeBox.possible except past m a = true)).image anchor
def superLines (except : Nat) (s : List Nat) (past : History) : List LL.Line :=
  base :: (s.map (EFLFreeBox.superLine except past) ++ (List.finRange 5).flatMap (fun a =>
    ((List.finRange 8).filter (freeAt past a)).map (cross a)))

theorem super_cut (except : Nat) (past : History) (m : Nat) : cut outPoint (EFLFreeBox.superLine except past m) = decode 8 m := by
  ext x
  have ne : outPoint x ∉ ((univ : Finset (Fin 5)).filter (fun a => EFLFreeBox.possible except past m a = true)).image anchor := by
    rintro h
    obtain ⟨a,_,eq⟩ := mem_image.mp h
    exact (partition _).mp (anchor_in a) x eq.symm
  simp [mem_cut,EFLFreeBox.superLine,ne,top]

theorem inside_super {except : Nat} {s : List Nat} {k : Nat → Digit} (legal : EFLFreeBox.Legal except s k) {past : History}
    (seen : ∀ e ∈ past, e.1 ∈ s) (fits : Fits past k) {m} (hm : m ∈ s) :
    lifted m (k m) ⊆ EFLFreeBox.superLine except past m := by
  apply union_subset_union_right
  rcases digit_cases (k m) with eq | ⟨a,eq⟩
  · rw [eq,EFLOuter8.small_empty];exact empty_subset _
  rw [eq,EFLOuter8.small_succ,singleton_subset_iff]
  apply mem_image.mpr
  refine ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  have nonzero : k m ≠ 0 := by simp [eq]
  have small : m = except ∨ (decode 8 m).card < 3 := by by_contra! h;exact nonzero (legal.1 m hm h.1 h.2)
  simp only [EFLFreeBox.possible,small,decide_true,Bool.true_and,List.all_eq_true]
  intro e he
  have old := fits e he
  by_cases same : e.1 = m
  · simp [same,← old,eq]
  · simp only [ite_eq_right same,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
    by_cases sameDigit : k m = k e.1
    · exact .inr (legal.2 m hm e.1 (seen e he) (Ne.symm same) nonzero sameDigit)
    · exact .inl (fun h => sameDigit (Fin.ext (by rw [eq];exact h.trans old.symm)))


end EFLFreeBox

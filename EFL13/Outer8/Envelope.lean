module
public import EFL13.Outer8.AnchorTree
public import EFL13.Outer8.Fibre
@[expose] public section
namespace EFLOuter8
open Finset EFLMask EFLRestColours EFL13Completion
def Fits (past : History) (k : Nat → Digit) := ∀ p ∈ past, (k p.1).val = p.2
def Legal (s : List Nat) (k : Nat → Digit) : Prop :=
  (∀ m ∈ s, 3 ≤ (decode 8 m).card → k m = 0) ∧
  ∀ m ∈ s, ∀ n ∈ s, m ≠ n → k m ≠ 0 → k m = k n → m &&& n = 0

def possible (past : History) (m : Nat) (a : Fin 5) : Bool :=
  decide ((decode 8 m).card < 3) && past.all (fun e =>
    if e.1=m then decide (a.val+1=e.2) else (a.val+1 != e.2 || (m &&& e.1)==0))
def superLine (past : History) (m : Nat) : LL.Line :=
  top m ∪ ((univ : Finset (Fin 5)).filter (fun a => possible past m a = true)).image anchor
def freeAt (past : History) (a : Fin 5) (x : Pt) :=
  !past.any (fun e => e.2 == a.val+1 && e.1.testBit x.val)
def superLines (s : List Nat) (past : History) : List LL.Line :=
  base :: (s.map (superLine past) ++ (List.finRange 5).flatMap (fun a =>
    ((List.finRange 8).filter (freeAt past a)).map (cross a)))

theorem super_cut (past : History) (m : Nat) : cut outPoint (superLine past m) = decode 8 m := by
  ext x
  have ne : outPoint x ∉ ((univ : Finset (Fin 5)).filter (fun a => possible past m a = true)).image anchor := by
    rintro h
    obtain ⟨a,_,eq⟩ := mem_image.mp h
    exact (partition _).mp (anchor_in a) x eq.symm
  simp [mem_cut,superLine,ne,top]

theorem inside_super {s : List Nat} {k : Nat → Digit} (legal : Legal s k) {past : History}
    (seen : ∀ e ∈ past, e.1 ∈ s) (fits : Fits past k) {m} (hm : m ∈ s) :
    lifted m (k m) ⊆ superLine past m := by
  apply union_subset_union_right
  rcases digit_cases (k m) with eq | ⟨a,eq⟩
  · rw [eq,small_empty];exact empty_subset _
  rw [eq,small_succ,singleton_subset_iff]
  apply mem_image.mpr
  refine ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  have nonzero : k m ≠ 0 := by simp [eq]
  have small : (decode 8 m).card < 3 := by by_contra! h;exact nonzero (legal.1 m hm h)
  simp only [possible,small,decide_true,Bool.true_and,List.all_eq_true]
  intro e he
  have old := fits e he
  by_cases same : e.1 = m
  · simp [same,← old,eq]
  · simp only [ite_eq_right same,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
    by_cases sameDigit : k m = k e.1
    · exact .inr (legal.2 m hm e.1 (seen e he) (Ne.symm same) nonzero sameDigit)
    · exact .inl (fun h => sameDigit (Fin.ext (by rw [eq];exact h.trans old.symm)))

theorem free_past {s : List Nat} {k : Nat → Digit} {past : History}
    (seen : ∀ e ∈ past, e.1 ∈ s) (fits : Fits past k) (a : Fin 5) (x : Pt)
    (ok : available s k a x = true) : freeAt past a x = true := by
  simp only [available,freeAt,Bool.not_eq_true',List.any_eq_false,Bool.and_eq_true,beq_iff_eq] at ok ⊢
  intro e he both
  exact ok e.1 (seen e he) ⟨(fits e he).trans both.1,both.2⟩

/-- Enlarging lines is sound when each line keeps its outside block, and small cuts are unchanged. -/
theorem color_of_enlarged {F B : Finset LL.Line} (g : LL.Space F)
    (extend : ∀ L ∈ F, ∃ U ∈ B, L ⊆ U ∧ cut outPoint U = cut outPoint L ∧
      ((cut outPoint L).card < 2 → L = U)) (col : Colorable B) : Colorable F := by
  classical
  choose t mb sub same tiny using extend
  obtain ⟨c,proper⟩ := col
  refine ⟨fun L => c ⟨t L.val L.property,mb _ _⟩,?_⟩
  intro L M ne meet
  apply proper
  · intro equality
    have eq := congrArg Subtype.val equality
    have cuts : cut outPoint L.val = cut outPoint M.val := (same _ L.property).symm.trans ((congrArg (cut outPoint) eq).trans (same _ M.property))
    apply ne;apply Subtype.ext
    by_cases two : 2 ≤ (cut outPoint L.val).card
    · exact unique_fibre g L.property M.property two Subset.rfl cuts.subset
    · exact (tiny _ L.property (by omega)).trans (eq.trans (tiny _ M.property (by rw [← cuts];omega)).symm)
  · obtain ⟨x,xl,xm⟩ := meet
    exact ⟨x,sub _ L.property xl,sub _ M.property xm⟩
end EFLOuter8

module
public import EFL13.M34.Overlap
@[expose] public section

namespace EFLM34Overlap
open Finset EFL13Geometry LL

def Valid (T : Family) (c : EFL13Geometry.Line → Nat) : Prop :=
  (∀ L ∈ T, c L < 13) ∧ ∀ L ∈ T, ∀ M ∈ T, L ≠ M → (L ∩ M).Nonempty → c L ≠ c M

/-- Two preassigned colour classes can be chosen before the remaining triples are coloured. -/
theorem reserve_two {T A B : Family} (lin : Linear T) (tri : ∀ M ∈ T, M.card = 3)
    (separate : Disjoint A B)
    (aOK : ∀ L ∈ A, ∀ M ∈ A, L ≠ M → Disjoint L M)
    (bOK : ∀ L ∈ B, ∀ M ∈ B, L ≠ M → Disjoint L M)
    (few : (T \ (A ∪ B)).card ≤ 21) :
    ∃ c, Valid T c ∧ (∀ L ∈ A, c L = 11) ∧ (∀ L ∈ B, c L = 12) := by
  classical
  let R := T \ (A ∪ B)
  have incl : R ⊆ T := sdiff_subset
  obtain ⟨col,bound,proper⟩ := EFLM26OneQuad.triples_colorable_eleven R
    (fun L hl M hm => lin L (incl hl) M (incl hm)) (fun L hl => tri L (incl hl)) few
  let c (L : EFL13Geometry.Line) := if L ∈ A then 11 else if L ∈ B then 12 else col L
  have ha (L) (h : L ∈ A) : c L = 11 := by simp [c,h]
  have hb (L) (h : L ∈ B) : c L = 12 := by
    have na : L ∉ A := fun m => disjoint_left.mp separate m h
    simp [c,h,na]
  have hr (L) (h : L ∈ T) (xa : L ∉ A) (xb : L ∉ B) : L ∈ R :=
    mem_sdiff.mpr ⟨h,by simpa only [mem_union,not_or] using And.intro xa xb⟩
  refine ⟨c,⟨?_,?_⟩,ha,hb⟩
  · intro L h
    by_cases a : L ∈ A
    · rw [ha L a]; decide
    by_cases b : L ∈ B
    · rw [hb L b]; decide
    simp only [c,ite_eq_right a,ite_eq_right b]
    exact (bound _ (hr L h a b)).trans (by decide)
  · intro L l M m ne hit
    have aa (lA : L ∈ A) (mA : M ∈ A) : False :=
      hit.ne_empty (disjoint_iff_inter_eq_empty.mp (aOK L lA M mA ne))
    have bb (lB : L ∈ B) (mB : M ∈ B) : False :=
      hit.ne_empty (disjoint_iff_inter_eq_empty.mp (bOK L lB M mB ne))
    by_cases la : L ∈ A <;> by_cases lb : L ∈ B <;> by_cases ma : M ∈ A <;> by_cases mb : M ∈ B <;>
      simp [c,la,lb,ma,mb] <;> first
      | exact False.elim (aa la ma)
      | exact False.elim (bb lb mb)
      | exact proper _ (hr L l la lb) _ (hr M m ma mb) ne hit
      | have := bound M (hr M m ma mb); omega
      | have := bound L (hr L l la lb); omega

end EFLM34Overlap

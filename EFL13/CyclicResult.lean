module
public import EFL13.CyclicTail
@[expose] public section

namespace SixCyclic
open Finset Six
open SixCycle (IsCycleType)

private theorem add_reserved (F : Fam) (A : Line) {Z : Fam}
    (sub : Z ⊆ ordinary (univ \ A) (F.erase A)) (apart : Apart Z)
    {c : Line → Fin 12} (proper : Proper (F.erase A \ Z) c) :
    ∃ k : ↥F → Fin 13, ∀ L M, L ≠ M →
      (∃ x, x ∈ L.val ∧ x ∈ M.val) → k L ≠ k M := by
  classical
  let R := F.erase A \ Z
  have special (L : ↥F) (h : L.val ∉ R) : L.val = A ∨ L.val ∈ Z := by
    by_cases e : L.val = A
    · exact Or.inl e
    right
    by_contra n
    exact h (mem_sdiff.mpr ⟨mem_erase.mpr ⟨e,L.property⟩,n⟩)
  have avoids (L) (hl : L ∈ Z) (x) (hx : x ∈ L) : x ∉ A :=
    (mem_sdiff.mp ((mem_filter.mp (sub hl)).2 hx)).2
  refine ⟨fun L => if L.val ∈ R then (c L.val).castSucc else 12,?_⟩
  rintro L M diff ⟨x,hx,hm⟩ eq
  by_cases a : L.val ∈ R <;> by_cases b : M.val ∈ R <;>
    simp only [a,b,ite_true,ite_false] at eq
  · exact diff (Subtype.ext (proper _ a _ b _ hx hm
      (Fin.ext (congrArg (fun z : Fin 13 => z.val) eq))))
  · have v := congrArg Fin.val eq
    have h := (c L.val).isLt
    change (c L.val).val = 12 at v
    omega
  · have v := congrArg Fin.val eq
    have h := (c M.val).isLt
    change 12 = (c M.val).val at v
    omega
  · rcases special L a with u | u <;> rcases special M b with v | v
    · exact diff (Subtype.ext (u.trans v.symm))
    · exact avoids _ v _ hm (u ▸ hx)
    · exact avoids _ u _ hx (v ▸ hm)
    · exact diff (Subtype.ext (apart _ u _ v _ hx hm))

/-- The two cyclic configurations admit a thirteen-colouring by the
structural cross-pair peeling order. -/
theorem color_cycle (F : Fam) (A : Line)
    (complete : ∀ x y : P, x ≠ y → ∃ L ∈ F, x ∈ L ∧ y ∈ L)
    (seven : (univ \ A).card = 7)
    (good : Good (univ \ A) (F.erase A))
    (wide : ∀ L ∈ F.erase A, ¬ L ⊆ univ \ A → width (univ \ A) L ≤ 2)
    (pairs : ∀ L ∈ ordinary (univ \ A) (F.erase A), L.card = 2)
    (cyc : IsCycleType (ordinary (univ \ A) (F.erase A))) :
    ∃ c : ↥F → Fin 13, ∀ L M, L ≠ M →
      (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  let X := univ \ A
  let R := F.erase A
  let S := ordinary X R
  have inside (L) (hL : L ∈ S) : L ⊆ X := (mem_filter.mp hL).2
  obtain ⟨Z,sub,apart,_,v,vX,old,new⟩ := reserve_cycle seven inside cyc
  have cross : ∀ a ∉ X, ∀ x ∈ X, ∃ L ∈ R, a ∈ L ∧ x ∈ L := by
    intro a ha x hx
    have inA : a ∈ A := by simpa [X] using ha
    have outA := (mem_sdiff.mp hx).2
    obtain ⟨L,hL,al,xl⟩ := complete a x (fun eq => outA (eq ▸ inA))
    exact ⟨L,mem_erase.mpr ⟨fun eq => outA (eq ▸ xl),hL⟩,al,xl⟩
  have outer : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ L ∈ R, x ∈ L ∧ y ∈ L := by
    intro x hx y _ ne
    obtain ⟨L,hL,xl,yl⟩ := complete x y ne
    exact ⟨L,mem_erase.mpr ⟨fun eq => (mem_sdiff.mp hx).2 (eq ▸ xl),hL⟩,xl,yl⟩
  have geom : Geometry X R := ⟨seven,good,
    fun L hL => wide L (mem_filter.mp hL).1 (mem_filter.mp hL).2,pairs,old,cross,outer⟩
  obtain ⟨c,hc⟩ := color_tail geom vX sub new
  exact add_reserved F A sub apart hc

/-- All complete 36-line spaces on thirteen points with a six-point line
are thirteen-line-colourable. -/
theorem color36 (F : Fam) (number : F.card = 36)
    (length : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (complete : ∀ x y : P, x ≠ y → ∃ L ∈ F, x ∈ L ∧ y ∈ L)
    (anchor : ∃ A ∈ F, A.card = 6) :
    ∃ c : ↥F → Fin 13, ∀ L M, L ≠ M →
      (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  obtain ⟨A,hA,h6⟩ := anchor
  obtain ⟨seven,good,bound,sparse | ⟨_,pairs,cyclic,wide,_⟩⟩ :=
    SixRepair.exact36_split F A hA h6 number length linear complete
  · exact SixCaps.color_with_reservation F A seven good (SixCaps.reserve_sparse good seven bound sparse)
  · exact color_cycle F A complete seven good wide pairs cyclic

#check @color36
end SixCyclic

module
public import EFL13.Intervals
public import EFL13.Spiegel
public import EFL13.PairColour
@[expose] public section

namespace EFLIntervals
open Finset EFLReflection
variable {n : ℕ} [NeZero n]

private def residue (k : ℕ) : Fin n := ⟨k % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

private theorem reflects_interval (e : Fin n ≃ Fin n) (L : Finset (Fin n)) (l h : ℕ)
    (bound : h ≤ n) (inside : ∀ x, x ∈ L ↔ l ≤ (e x).val ∧ (e x).val < h) :
    Reflects (G := Fin n) e L (residue (l+h-1)) := by
  intro x hx
  obtain ⟨left,right⟩ := (inside x).mp hx
  let j : Fin n := ⟨l+(h-1-(e x).val),by omega⟩
  refine ⟨e.symm j, (inside _).mpr ?_, ?_⟩
  · rw [e.apply_symm_apply]
    dsimp [j]; omega
  · rw [e.apply_symm_apply, eq_sub_iff_add_eq]
    apply Fin.ext
    change (l+(h-1-(e x).val)+(e x).val) % n = (l+h-1) % n
    congr 1; omega

/-- Two arbitrary non-pair lines can be placed in consecutive intervals.
All other lines have size two. Completeness and an odd order are unnecessary. -/
theorem two_anchors (F : Finset (Finset (Fin n))) (A B : Finset (Fin n))
    (different : A ≠ B) (bigA : 3 ≤ A.card)
    (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (touch : (A ∩ B).card ≤ 1)
    (others : ∀ L ∈ F, 3 ≤ L.card → L = A ∨ L = B) :
    ∃ c : Finset (Fin n) → Fin n, Proper F c := by
  obtain ⟨e,u,v,w,bound,hu,hv,_,insideA,insideB⟩ := labelled A B
  have cardA : u+v = A.card := by rw [hu,hv,card_sdiff_add_card_inter]
  let a : Fin n := residue (0+(u+v)-1)
  let b : Fin n := residue (u+(u+v+w)-1)
  let center (L : Finset (Fin n)) := if L = A then a else b
  have ra : Reflects e A a := reflects_interval e A 0 (u+v) (by omega)
    (fun x => by simpa using insideA x)
  have rb : Reflects e B b := reflects_interval e B u (u+v+w) bound insideB
  have nofixed (x : Fin n) (xa : x ∈ A) (xb : x ∈ B) : a - e x ≠ e x := by
    have low := ((insideB x).mp xb).1
    have high := (insideA x).mp xa
    have eu : (e x).val = u := by omega
    have ha : a = e x := by
      apply Fin.ext
      change (0+(u+v)-1) % n = (e x).val
      have eq : 0+(u+v)-1 = u := by omega
      rw [eq,Nat.mod_eq_of_lt (by omega)]; omega
    rw [ha,sub_self]
    intro h
    have h0 := congrArg Fin.val h
    change 0 = (e x).val at h0
    omega
  refine ⟨_,proper_of_reflections F e e.injective center size linear ?_ ?_⟩
  · intro L hl big
    rcases others L hl big with rfl | rfl
    · simpa [center] using ra
    · simpa [center,different.symm] using rb
  · intro L hl M hm lbig mbig x xl xm fL fM
    rcases others L hl lbig with rfl | rfl <;> rcases others M hm mbig with rfl | rfl
    · rfl
    · exact False.elim (nofixed x xl xm (by simpa [center] using fL))
    · exact False.elim (nofixed x xm xl (by simpa [center] using fM))
    · rfl

/-- The palette bound depends on the number of points rather than the number of pairs. -/
theorem at_most_two (F : Finset (Finset (Fin n))) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (few : (F.filter (fun L => 3 ≤ L.card)).card ≤ 2) :
    ∃ c : Finset (Fin n) → Fin n, Proper F c := by
  classical
  let T := F.filter (fun L => 3 ≤ L.card)
  by_cases two : T.card = 2
  · obtain ⟨A,B,ab,heq⟩ := card_eq_two.mp two
    have hA : A ∈ T := by rw [heq]; simp
    have hB : B ∈ T := by rw [heq]; simp
    obtain ⟨ha,big⟩ := mem_filter.mp hA
    obtain ⟨hb,_⟩ := mem_filter.mp hB
    apply two_anchors F A B ab big size linear (linear A ha B hb ab)
    intro L hl large
    have mem : L ∈ T := mem_filter.mpr ⟨hl,large⟩
    simpa [heq] using mem
  by_cases pos : T.Nonempty
  · obtain ⟨A,ha⟩ := pos
    obtain ⟨hA,big⟩ := mem_filter.mp ha
    apply EFLPairs.one_anchor_coloured F A (card_pos.mp (by omega))
    · intro L hl ne
      have low := size L hl
      by_contra h
      have mem : L ∈ T := mem_filter.mpr ⟨hl,by omega⟩
      exact ne (card_le_one.mp (show T.card ≤ 1 by change T.card ≤ 2 at few; omega) L mem A ha)
    · intro L hl ne
      exact linear A hA L hl ne.symm
  refine ⟨_,EFLPairs.pairs_coloured F ?_⟩
  intro L hl
  have low := size L hl
  by_contra h
  exact pos ⟨L,mem_filter.mpr ⟨hl,by omega⟩⟩

end EFLIntervals

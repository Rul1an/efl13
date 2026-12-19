module
public import ClaudeM36.Transport
@[expose] public section
namespace CodexTwoQuadClasses
open ClaudeM36 Finset EFL13Geometry ClaudeM36.StarIso
def classSize (h : ℕ) (c : Fin 5) : ℕ := [4 + h, 4 - h, 4 - h, h, 1].getD c.val 0

/-- Zuiver propositioneel: de drie karakteriseringen bepalen elke kleurklasse exact. -/
theorem colors_of {PA PB PP : Prop} {v : Fin 5} (hA : PA ↔ (v = 1 ∨ v = 3))
    (hB : PB ↔ (v = 2 ∨ v = 3)) (hP : PP ↔ v = 4) :
    (v = 0 ↔ ¬PP ∧ ¬(PA ∨ PB)) ∧ (v = 1 ↔ PA ∧ ¬PB) ∧ (v = 2 ↔ PB ∧ ¬PA) ∧
      (v = 3 ↔ PA ∧ PB) := by
  rw [hA, hB, hP]
  clear hA hB hP
  revert v
  decide

theorem class_exact {A B : Line} {p : Fin 13} (hA4 : A.card = 4) (hB4 : B.card = 4)
    (pA : p ∉ A) (pB : p ∉ B) (h1 : (A ∩ B).card ≤ 1) :
    ∀ c, (univ.filter (fun x => colOf A B p x = c)).card = classSize (A ∩ B).card c := by
  -- Elke kleurklasse is exact een verzameling, via col_four / mem_A_iff / mem_B_iff.
  have key := fun x => colors_of (mem_A_iff (B := B) pA x) (mem_B_iff (A := A) pB x)
    (col_four (A := A) (B := B) (p := p) x).symm
  have e0 : univ.filter (fun x => colOf A B p x = 0) = (univ \ (A ∪ B)).erase p := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_erase, mem_sdiff, mem_union, ne_eq]
    exact (key x).1
  have e1 : univ.filter (fun x => colOf A B p x = 1) = A \ B := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
    exact (key x).2.1
  have e2 : univ.filter (fun x => colOf A B p x = 2) = B \ A := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
    exact (key x).2.2.1
  have e3 : univ.filter (fun x => colOf A B p x = 3) = A ∩ B := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_inter]
    exact (key x).2.2.2
  have e4 : univ.filter (fun x => colOf A B p x = 4) = {p} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact col_four x
  have hU : (A ∪ B).card + (A ∩ B).card = 8 := by rw [card_union_add_card_inter, hA4, hB4]
  have s0 : ((univ \ (A ∪ B)).erase p).card = 12 - (A ∪ B).card := by
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ p, by simp [pA, pB]⟩),
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  have s1 : (A \ B).card + (A ∩ B).card = 4 := by rw [card_sdiff_add_card_inter, hA4]
  have s2 : (B \ A).card + (A ∩ B).card = 4 := by
    have := card_sdiff_add_card_inter B A
    rw [inter_comm, hB4] at this
    exact this
  have n0 : (univ.filter (fun x => colOf A B p x = 0)).card = 4 + (A ∩ B).card := by
    rw [e0, s0]; omega
  have n1 : (univ.filter (fun x => colOf A B p x = 1)).card = 4 - (A ∩ B).card := by
    rw [e1]; omega
  have n2 : (univ.filter (fun x => colOf A B p x = 2)).card = 4 - (A ∩ B).card := by
    rw [e2]; omega
  have n3 : (univ.filter (fun x => colOf A B p x = 3)).card = (A ∩ B).card := by
    rw [e3]
  have n4 : (univ.filter (fun x => colOf A B p x = 4)).card = 1 := by
    rw [e4, card_singleton]
  intro c
  rcases c with ⟨_ | _ | _ | _ | _ | n, hc⟩
  · exact n0
  · exact n1
  · exact n2
  · exact n3
  · exact n4
  · omega

theorem types_eq {Q : Family} (lin : Linear Q) {A B : Line} (hA : A ∈ Q) (hB : B ∈ Q)
    (hA4 : A.card = 4) (hB4 : B.card = 4) {p : Fin 13} :
    (starOf Q p).val.map (typ (colOf A B p)) = mkM (counts (colOf A B p) (starOf Q p)) :=
  decomp _ (five_types lin hA hB hA4 hB4)

theorem classes0 : ∀ c, (univ.filter (fun x => colOf (EFL13RankSixCatalogue.line 15)
    (EFL13RankSixCatalogue.line 240) 8 x = c)).card = classSize 0 c := by decide +kernel
theorem classes1 : ∀ c, (univ.filter (fun x => colOf (EFL13RankSixCatalogue.line 15)
    (EFL13RankSixCatalogue.line 120) 7 x = c)).card = classSize 1 c := by decide +kernel


end CodexTwoQuadClasses

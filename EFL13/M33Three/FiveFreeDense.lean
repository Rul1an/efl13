module
public import EFL13.M33Three.FiveFreeSeats

@[expose] public section
namespace EFL13M33Three.FiveFree
open Finset EFLOuter8 EFLRainbow8 EFL13Completion EFL13Geometry

theorem fewSmall (k : Nat → Fin 6) (g : LL.Space (keyFamily edges k))
    (small : (univ.filter fun i => (assigned k i).card ≤ 1).card ≤ 2) :
    Spare (keyFamily edges k) EFLOuter8.base := by
  classical
  have legal := EFLK8KeyBudget.key_legal k g
  by_cases used : ∀ i, 1 ≤ (assigned k i).card
  · apply lightFree k legal used
    exact (card_le_card (fun i h => mem_filter.mpr
      ⟨mem_univ i,le_of_eq (mem_filter.mp h).2⟩)).trans small
  push Not at used
  obtain ⟨i,hi⟩ := used
  have existsJ : ∃ j, j ≠ i ∧ ∀ u, u ≠ i → u ≠ j → 2 ≤ (assigned k u).card := by
    by_cases h : ∃ j, j ≠ i ∧ (assigned k j).card ≤ 1
    · obtain ⟨j,ji,hj⟩ := h
      refine ⟨j,ji,?_⟩
      intro u ui uj
      by_contra! h
      have sub : ({u,i,j} : Finset (Fin 5)) ⊆ univ.filter fun v => (assigned k v).card ≤ 1 := by
        intro v hv
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        simp only [mem_insert,mem_singleton] at hv
        rcases hv with rfl|rfl|rfl <;> omega
      have le := (card_le_card sub).trans small
      rw [card_insert_of_notMem (by simp [ui,uj]),card_pair ji.symm] at le
      omega
    obtain ⟨j,ji⟩ := exists_ne i
    refine ⟨j,ji,fun u ui _ => ?_⟩
    exact Nat.lt_of_not_ge (fun hu => h ⟨u,ui,hu⟩)
  obtain ⟨j,ji,hj⟩ := existsJ
  exact unused legal i j ji.symm (card_eq_zero.mp (by omega)) hj

theorem dense (k : Nat → Fin 6) (g : LL.Space (keyFamily edges k))
    (many : 12 ≤ count (keyFamily edges k) 3) : Spare (keyFamily edges k) EFLOuter8.base := by
  apply fewSmall k g
  let S := univ.filter fun i => (assigned k i).card ≤ 1
  have inside : ∑ i ∈ S, (assigned k i).card ≤ S.card := by
    calc
      _ ≤ ∑ _i ∈ S, 1 := sum_le_sum (fun i hi => (mem_filter.mp hi).2)
      _ = S.card := by simp
  have outside : ∑ i ∈ univ \ S, (assigned k i).card ≤ (univ \ S).card * 4 := by
    calc
      _ ≤ ∑ _i ∈ univ \ S, 4 := sum_le_sum (fun i _ => EFLK8KeyBudget.row_le_four k g i)
      _ = _ := by simp
  have total := total_triples k
  have partition := sum_sdiff (f := fun i => (assigned k i).card) (subset_univ S)
  have size := card_sdiff_of_subset (subset_univ S)
  have five : (univ : Finset (Fin 5)).card = 5 := rfl
  have bound : S.card ≤ 5 := (card_le_card (subset_univ S)).trans five.le
  change S.card ≤ 2
  omega

end EFL13M33Three.FiveFree

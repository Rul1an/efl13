module
public import EFL13.M33Three.ReserveFlex
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}

theorem distinct_three (X Y Z : Line) (hx : 2 ≤ X.card) (hy : 2 ≤ Y.card)
    (hz : 2 ≤ Z.card) (size : 3 ≤ (X ∪ Y ∪ Z).card) :
    ∃ b ∈ X, ∃ c ∈ Y, ∃ d ∈ Z, b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨c,hc,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b} : Line).card < Y.card by rw [card_singleton]; omega)
  have bc : b ≠ c := Ne.symm (by simpa using out)
  by_cases sub : Z ⊆ ({b,c} : Line)
  · have eq := eq_of_subset_of_card_le sub (by rw [card_pair bc]; exact hz)
    obtain ⟨a,ha,away⟩ := exists_mem_notMem_of_card_lt_card
      (show ({b,c} : Line).card < (X ∪ Y ∪ Z).card by rw [card_pair bc]; omega)
    have mem := (mem_union.mp ha).resolve_right (fun m => away (sub m))
    simp only [mem_insert,mem_singleton,not_or] at away
    rcases mem_union.mp mem with ax|ay
    · exact ⟨a,ax,c,hc,b,by simp [eq],away.2,away.1,bc.symm⟩
    exact ⟨b,hb,a,ay,c,by simp [eq],Ne.symm away.1,bc,away.2⟩
  obtain ⟨d,hd,ne⟩ := not_subset.mp sub
  simp only [mem_insert,mem_singleton,not_or] at ne
  exact ⟨b,hb,c,hc,d,hd,bc,Ne.symm ne.1,Ne.symm ne.2⟩

theorem four_outside (X Y Z : Line) (hx : 3 ≤ X.card) (hy : 3 ≤ Y.card)
    (hz : 3 ≤ Z.card) (size : 4 ≤ (X ∪ Y ∪ Z).card) (a : Fin 13) :
    ∃ b ∈ X.erase a, ∃ c ∈ Y.erase a, ∃ d ∈ Z.erase a, b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have loss (B : Line) : B.card ≤ (B.erase a).card + 1 := by
    by_cases h : a ∈ B
    · rw [card_erase_of_mem h]; omega
    rw [erase_eq_of_notMem h]; omega
  apply distinct_three
  · have := loss X; omega
  · have := loss Y; omega
  · have := loss Z; omega
  have eq : X.erase a ∪ Y.erase a ∪ Z.erase a = (X ∪ Y ∪ Z).erase a := by
    ext; simp; tauto
  rw [eq]
  have := loss (X ∪ Y ∪ Z)
  omega
end EFL13M33Three.Outside.Regular.Reserve

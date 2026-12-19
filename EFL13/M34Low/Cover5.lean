module
public import EFL13.M34Low.Split
public import EFL13.M34Low.Cover5Rows0
public import EFL13.M34Low.Cover5Rows1
@[expose] public section

namespace EFLM34Low
open Finset

theorem normalized_reserve5 {G : Graph5} (sub : G ⊆ allEdges 7)
    (card : G.card = 12) (degree : degrees5 G) : ∃ R S X, valid5 G R S X := by
  classical
  let L := inside G (otherSide high5)
  let H := inside G high5
  let A := links G high5 5
  let B := links G high5 6
  have side : otherSide high5 = ({5,6} : Finset (Fin 7)) := by decide
  have la : A ⊆ high5 := filter_subset _ _
  have lb : B ⊆ high5 := filter_subset _ _
  have lo : L ⊆ ({ll5} : Graph5) :=
    (inside_sub sub (otherSide high5)).trans (by decide)
  have hc : H ⊆ high5.powersetCard 2 := inside_sub sub high5
  have one : H.card + 4 = 12 + L.card := by
    have d := internal_count sub high5 (by
      intro x hx
      rw [side] at hx
      rcases mem_insert.mp hx with rfl | hx
      · exact degree 5
      · obtain rfl := mem_singleton.mp hx
        exact degree 6)
    rwa [card] at d
  have s : G = H ∪ star5 5 A ∪ star5 6 B ∪ L := by
    have d := graph_split sub high5
    rw [side,biUnion_insert,singleton_biUnion,← union_assoc] at d
    exact d
  have aSum : 2 = A.card + (incidentOn L 5).card := by
    have e := low_degree sub high5 (x := 5) (by decide)
    rwa [show (incidentOn G 5).card = 2 from degree 5] at e
  have bSum : 2 = B.card + (incidentOn L 6).card := by
    have e := low_degree sub high5 (x := 6) (by decide)
    rwa [show (incidentOn G 6).card = 2 from degree 6] at e
  by_cases ll : ll5 ∈ G
  · have inL : ll5 ∈ L := mem_filter.mpr ⟨ll,by decide⟩
    have eL : L = {ll5} := eq_of_subset_of_card_le lo (by rw [card_singleton]; exact card_pos.mpr ⟨_,inL⟩)
    rw [eL] at s one aSum bSum
    have i5 : (incidentOn ({ll5} : Graph5) 5).card = 1 := by decide
    have i6 : (incidentOn ({ll5} : Graph5) 6).card = 1 := by decide
    rw [i5] at aSum
    rw [i6] at bSum
    have h9 : H.card = 9 := by rw [card_singleton] at one; omega
    have built : G = build5 H A B true := s
    rw [built] at degree ⊢
    exact cover5_1 (mem_powersetCard.mpr ⟨la,by omega⟩)
      (mem_powersetCard.mpr ⟨lb,by omega⟩) (mem_powersetCard.mpr ⟨hc,h9⟩) degree
  · have eL : L = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain rfl := mem_singleton.mp (lo hx)
      exact ll (mem_filter.mp hx).1
    rw [eL] at s one aSum bSum
    have i5 : (incidentOn (∅ : Graph5) 5).card = 0 := by decide
    have i6 : (incidentOn (∅ : Graph5) 6).card = 0 := by decide
    rw [i5] at aSum
    rw [i6] at bSum
    have h8 : H.card = 8 := by rw [card_empty] at one; omega
    have built : G = build5 H A B false := s
    rw [built] at degree ⊢
    exact cover5_0 (mem_powersetCard.mpr ⟨la,by omega⟩)
      (mem_powersetCard.mpr ⟨lb,by omega⟩) (mem_powersetCard.mpr ⟨hc,h8⟩) degree

end EFLM34Low

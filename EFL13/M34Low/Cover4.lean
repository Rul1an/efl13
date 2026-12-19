module
public import EFL13.M34Low.Canon4
public import EFL13.M34Low.Cover4Rows0
public import EFL13.M34Low.Cover4Rows1
public import EFL13.M34Low.Cover4Rows2
public import EFL13.M34Low.Cover4Rows3
@[expose] public section

namespace EFLM34Low
open Finset

private theorem classify4 (G : Graph4) (sub : G ⊆ allEdges 8) (card : G.card = 12)
    (degree : degrees4 G) (lo : inside G low4 ∈ lowTypes4)
    (aFix : links G high4 4 = first4 (links G high4 4).card) :
    ∃ R S X, valid4 G R S X := by
  let L := inside G low4
  let H := inside G high4
  let A := links G high4 4
  let B := links G high4 5
  let C := links G high4 6
  let D := links G high4 7
  have side : otherSide high4 = ({4,5,6,7} : Finset (Fin 8)) := by decide
  have la : A ⊆ high4 := filter_subset _ _
  have lb : B ⊆ high4 := filter_subset _ _
  have lc : C ⊆ high4 := filter_subset _ _
  have ld : D ⊆ high4 := filter_subset _ _
  have hc : H ⊆ high4.powersetCard 2 := inside_sub sub high4
  have one : H.card = 4 + L.card := by
    have d := internal_count sub high4 (by
      intro x hx
      rw [← low4_spec] at hx
      have low : ¬ x.val < 4 :=
        (by decide : ∀ i : Fin 8, i ∈ low4 → ¬ i.val < 4) x hx
      simpa [low] using degree x)
    rw [← low4_spec,card] at d
    change H.card + 2 * low4.card = 12 + L.card at d
    have four : low4.card = 4 := by decide
    omega
  have s : G = build4 H L A B C D := by
    have d := graph_split sub high4
    rw [← low4_spec] at d
    simp only [low4,biUnion_insert,singleton_biUnion,← union_assoc] at d
    exact d
  have ldeg (x : Fin 8) (hx : x ∈ low4) :
      2 = (links G high4 x).card + (incidentOn L x).card := by
    have outside : x ∉ high4 := (mem_sdiff.mp (low4_spec ▸ hx)).2
    have e := low_degree sub high4 outside
    have lo : ¬ x.val < 4 := (by decide : ∀ i : Fin 8, i ∈ low4 → ¬ i.val < 4) x hx
    have ed : (incidentOn G x).card = 2 := by simpa [lo] using degree x
    rw [← low4_spec, ed] at e
    exact e
  have aSum : 2 = A.card + (incidentOn L 4).card := ldeg 4 (by decide)
  have bSum : 2 = B.card + (incidentOn L 5).card := ldeg 5 (by decide)
  have cSum : 2 = C.card + (incidentOn L 6).card := ldeg 6 (by decide)
  have dSum : 2 = D.card + (incidentOn L 7).card := ldeg 7 (by decide)
  change L ∈ lowTypes4 at lo
  simp only [lowTypes4,List.mem_cons,List.mem_nil_iff,or_false] at lo
  rcases lo with l0 | l1 | l2 | l3
  all_goals first
    | rw [l0] at s one aSum bSum cSum dSum
      have a : A.card = 2 := by change 2 = A.card + 0 at aSum; omega
      have b : B.card = 2 := by change 2 = B.card + 0 at bSum; omega
      have c : C.card = 2 := by change 2 = C.card + 0 at cSum; omega
      have d : D.card = 2 := by change 2 = D.card + 0 at dSum; omega
      have h : H.card = 4 := one
      have af : A = ({0,1} : Finset (Fin 8)) := by
        change A = first4 A.card at aFix
        rw [a] at aFix
        exact aFix
      rw [af] at s
      rw [s] at degree ⊢
      exact cover4_0 (mem_powersetCard.mpr ⟨lb,b⟩) (mem_powersetCard.mpr ⟨lc,c⟩)
        (mem_powersetCard.mpr ⟨ld,d⟩) (mem_powersetCard.mpr ⟨hc,h⟩) degree
    | rw [l1] at s one aSum bSum cSum dSum
      have a : A.card = 1 := by change 2 = A.card + 1 at aSum; omega
      have b : B.card = 1 := by change 2 = B.card + 1 at bSum; omega
      have c : C.card = 2 := by change 2 = C.card + 0 at cSum; omega
      have d : D.card = 2 := by change 2 = D.card + 0 at dSum; omega
      have h : H.card = 5 := one
      have af : A = ({0} : Finset (Fin 8)) := by
        change A = first4 A.card at aFix
        rw [a] at aFix
        exact aFix
      rw [af] at s
      rw [s] at degree ⊢
      exact cover4_1 (mem_powersetCard.mpr ⟨lb,b⟩) (mem_powersetCard.mpr ⟨lc,c⟩)
        (mem_powersetCard.mpr ⟨ld,d⟩) (mem_powersetCard.mpr ⟨hc,h⟩) degree
    | rw [l2] at s one aSum bSum cSum dSum
      have a : A.card = 1 := by change 2 = A.card + 1 at aSum; omega
      have b : B.card = 1 := by change 2 = B.card + 1 at bSum; omega
      have c : C.card = 1 := by change 2 = C.card + 1 at cSum; omega
      have d : D.card = 1 := by change 2 = D.card + 1 at dSum; omega
      have h : H.card = 6 := one
      have af : A = ({0} : Finset (Fin 8)) := by
        change A = first4 A.card at aFix
        rw [a] at aFix
        exact aFix
      rw [af] at s
      rw [s] at degree ⊢
      exact cover4_2 (mem_powersetCard.mpr ⟨lb,b⟩) (mem_powersetCard.mpr ⟨lc,c⟩)
        (mem_powersetCard.mpr ⟨ld,d⟩) (mem_powersetCard.mpr ⟨hc,h⟩) degree
    | rw [l3] at s one aSum bSum cSum dSum
      have a : A.card = 0 := by change 2 = A.card + 2 at aSum; omega
      have b : B.card = 1 := by change 2 = B.card + 1 at bSum; omega
      have c : C.card = 1 := by change 2 = C.card + 1 at cSum; omega
      have d : D.card = 2 := by change 2 = D.card + 0 at dSum; omega
      have h : H.card = 6 := one
      have af : A = ∅ := card_eq_zero.mp a
      rw [af] at s
      rw [s] at degree ⊢
      exact cover4_3 (mem_powersetCard.mpr ⟨lb,b⟩) (mem_powersetCard.mpr ⟨lc,c⟩)
        (mem_powersetCard.mpr ⟨ld,d⟩) (mem_powersetCard.mpr ⟨hc,h⟩) degree

theorem normalized_reserve4 {G : Graph4} (sub : G ⊆ allEdges 8)
    (card : G.card = 12) (degree : degrees4 G) : ∃ R S X, valid4 G R S X :=
  normalized_via G sub card degree classify4

end EFLM34Low

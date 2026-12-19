module
public import EFL13.Reserve
@[expose] public section

namespace EFLFisherExtra
open Finset Rangreserve

/-- An undirected edge may occur in either orientation, but is unique if present. -/
def AtMostOneEdge {α : Type*} (F : Finset α) (edge : α → α → Prop) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, edge a b → ∀ c ∈ F, ∀ d ∈ F, edge c d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

section Gram
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edges record distinct lines with empty intersection. -/
def DisjEdge (a b : Finset V) : Prop := a ≠ b ∧ Disjoint a b

omit [Fintype V] in
private theorem pair_form (c : Finset V → ℚ) {a b : Finset V}
    (ab : a ≠ b) (dis : Disjoint a b) :
    vorm ({a,b} : Finset (Finset V)) c =
      (c a - c b)^2 + ((a.card : ℚ) - 2) * c a^2 + ((b.card : ℚ) - 2) * c b^2 := by
  simp [vorm,ab,ab.symm,dis,dis.symm]
  ring

private theorem pair_kernel {F : Finset (Finset V)} (lin : EFLResearch.LinearOn F)
    (size : ∀ L ∈ F, 2 ≤ L.card) (few : AtMostOneEdge F DisjEdge)
    {a b : Finset V} (ha : a ∈ F) (hb : b ∈ F) (edge : DisjEdge a b)
    (c : Finset V → ℚ) (hc : ∀ x, som F c x = 0) : ∀ L ∈ F, c L = 0 := by
  let P : Finset (Finset V) := {a,b}
  let R := F \ P
  have subP : P ⊆ F := insert_subset ha (singleton_subset_iff.mpr hb)
  have subR : R ⊆ F := sdiff_subset
  have split : R ∪ P = F := sdiff_union_of_subset subP
  have dis : Disjoint R P := sdiff_disjoint
  have absent {L} (hl : L ∈ R) : L ≠ a ∧ L ≠ b := by
    have := (mem_sdiff.mp hl).2
    simpa [P,not_or] using this
  have noRest : ∀ L ∈ R, ∀ M ∈ R, L ≠ M → ¬ Disjoint L M := by
    intro L hL M hM lm wrong
    rcases few L (subR hL) M (subR hM) ⟨lm,wrong⟩ a ha b hb edge with h | h
    · exact (absent hL).1 h.1
    · exact (absent hL).2 h.1
  have crossing : ∀ L ∈ R, ∀ M ∈ P, ¬ Disjoint L M := by
    intro L hL M hM wrong
    have lm : L ≠ M := by
      intro eq
      exact disjoint_left.mp dis hL (eq ▸ hM)
    rcases few L (subR hL) M (subP hM) ⟨lm,wrong⟩ a ha b hb edge with h | h
    · exact (absent hL).1 h.1
    · exact (absent hL).2 h.1
  have hn := gram lin c
  have zero : ∑ x, som F c x ^ 2 = 0 := sum_eq_zero fun x _ => by rw [hc x]; norm_num
  have decomposed : vorm F c = vorm R c + vorm P c := by rw [← split, vorm_union dis crossing]
  rw [zero, decomposed, pair_form c edge.1 edge.2] at hn
  have diagonal {L} (hL : L ∈ F) : (2 : ℚ) ≤ L.card := by exact_mod_cast size L hL
  have termA := mul_nonneg (sub_nonneg.mpr (diagonal ha)) (sq_nonneg (c a))
  have termB := mul_nonneg (sub_nonneg.mpr (diagonal hb)) (sq_nonneg (c b))
  have restSmall : vorm R c ≤ 0 := by
    linarith only [hn,termA,termB,sq_nonneg (c a - c b),sq_nonneg (∑ L ∈ F, c L)]
  have vanish := kliek_positief noRest (fun L hL => size L (subR hL)) c restSmall
  have restZero : vorm R c = 0 := by
    rw [vorm_congr (c' := fun _ => 0) vanish]
    simp [vorm]
  have sumSquare : (∑ L ∈ F, c L)^2 = 0 := by
    linarith only [hn,restZero,termA,termB,sq_nonneg (c a - c b),sq_nonneg (∑ L ∈ F, c L)]
  have diffSquare : (c a - c b)^2 = 0 := by
    linarith only [hn,restZero,termA,termB,sq_nonneg (c a - c b),sq_nonneg (∑ L ∈ F, c L)]
  have sumZero := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp sumSquare
  have equal := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp diffSquare
  have sumRest : ∑ L ∈ R, c L = 0 := sum_eq_zero vanish
  rw [← split, sum_union dis, sumRest, zero_add] at sumZero
  have pairSum : (∑ L ∈ P, c L) = c a + c b := by simp [P,edge.1]
  rw [pairSum] at sumZero
  have az : c a = 0 := by linarith only [equal,sumZero]
  have bz : c b = 0 := by linarith only [equal,sumZero]
  intro L hL
  rw [← split, mem_union] at hL
  rcases hL with hL | hL
  · exact vanish L hL
  · have eq : L = a ∨ L = b := by simpa [P] using hL
    rcases eq with rfl | rfl
    · exact az
    · exact bz

/-- At most one disjoint pair leaves the rational incidence rows independent. -/
theorem gram_at_most_one (F : Finset (Finset V)) (lin : EFLResearch.LinearOn F)
    (size : ∀ L ∈ F, 2 ≤ L.card) (few : AtMostOneEdge F DisjEdge) :
    LinearIndependent ℚ (fun i : F => rij i.1) ∧ F.card ≤ Fintype.card V := by
  apply card_le_of_onafhankelijk F
  intro c hc
  by_cases some : ∃ a ∈ F, ∃ b ∈ F, DisjEdge a b
  · obtain ⟨a,ha,b,hb,edge⟩ := some
    exact pair_kernel lin size few ha hb edge c hc
  have inter : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ¬ Disjoint a b :=
    fun a ha b hb ne dis => some ⟨a,ha,b,hb,ne,dis⟩
  have hg := gram lin c
  have hz : ∑ x, som F c x ^ 2 = 0 := sum_eq_zero fun x _ => by rw [hc x]; norm_num
  rw [hz] at hg
  exact kliek_positief inter size c (by linarith only [hg,sq_nonneg (∑ L ∈ F, c L)])

end Gram
end EFLFisherExtra

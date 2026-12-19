module
public import EFL13.M31Five.Peel
@[expose] public section
namespace EFLM31Five
open Finset EFL13Geometry EFLThreeFivesM25 EFLM34Overlap EFLMixedPairs
private theorem dropPoint (P : Family) {I U : Line} (sub : I ⊆ U) (x : Point) :
    EFLM31Five.tripBudget P U x ≤ EFLM31Five.tripBudget P I x := by
  by_cases xi : x ∈ I
  · simp [EFLM31Five.tripBudget,xi,sub xi]
  · by_cases xu : x ∈ U <;> simp [EFLM31Five.tripBudget,xi,xu]
    omega
private theorem freshPoint (P : Family) {I U : Line} (x : Point) (xi : x ∉ I) (xu : x ∈ U)
    (bound : deg P x ≤ 8) : EFLM31Five.tripBudget P U x + 1 ≤ EFLM31Five.tripBudget P I x := by
  simp [EFLM31Five.tripBudget,xi,xu];omega

private theorem rowMono (P : Family) {I U : Line} (sub : I ⊆ U) (B : Line) (e : Edge)
    (bound : ∀ x, deg P x ≤ 8) :
    EFLM31Five.tripBudget P U e.1 + EFLM31Five.tripBudget P U e.2 + (decide (line e ∩ (U ∪ B)).Nonempty).toNat ≤
    EFLM31Five.tripBudget P I e.1 + EFLM31Five.tripBudget P I e.2 + (decide (line e ∩ (I ∪ B)).Nonempty).toNat := by
  have x := dropPoint P sub e.1
  have y := dropPoint P sub e.2
  have cap : (decide (line e ∩ (U ∪ B)).Nonempty).toNat ≤ 1 := by cases decide (line e ∩ (U ∪ B)).Nonempty <;> decide
  by_cases first : e.1 ∉ I ∧ e.1 ∈ U
  · have := freshPoint P e.1 first.1 first.2 (bound e.1);omega
  by_cases second : e.2 ∉ I ∧ e.2 ∈ U
  · have := freshPoint P e.2 second.1 second.2 (bound e.2);omega
  have incl : line e ∩ (U ∪ B) ⊆ line e ∩ (I ∪ B) := by
    intro z h
    obtain ⟨le,ub⟩ := mem_inter.mp h
    refine mem_inter.mpr ⟨le,?_⟩
    rcases mem_union.mp ub with u | b
    · apply mem_union_left
      rcases mem_insert.mp le with rfl | s
      · exact not_not.mp (fun bad => first ⟨bad,u⟩)
      · obtain rfl := mem_singleton.mp s
        exact not_not.mp (fun bad => second ⟨bad,u⟩)
    · exact mem_union_right _ b
  by_cases h : (line e ∩ (U ∪ B)).Nonempty
  · have hh := h.mono incl
    simp [h,hh];omega
  · simp [h];omega

private theorem peelMono (P : Family) {I U : Line} (sub : I ⊆ U) (B : Line) (es : List Edge)
    (bound : ∀ x, deg P x ≤ 8) (old : peelOK (EFLM31Five.tripBudget P I) (I ∪ B) es = true) :
    peelOK (EFLM31Five.tripBudget P U) (U ∪ B) es = true := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨yes,tail⟩ := Bool.and_eq_true_iff.mp old
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,ih tail⟩
    exact lt_of_le_of_lt (Nat.add_le_add_right (rowMono P sub B e bound) _) (of_decide_eq_true yes)

attribute [local instance 2500] Finset.decidableDforallFinset

theorem plan_mono (p : FivePlan) (P : Family) {I U : Line} (sub : I ⊆ U) (bound : ∀ x, deg P x ≤ 8)
    (dis : Disjoint U ((family p.reserve).biUnion id)) (old : p.ok P I = true) : p.ok P U = true := by
  obtain ⟨pre,ok⟩ := Bool.and_eq_true_iff.mp old
  obtain ⟨eq,matchR⟩ := (of_decide_eq_true pre : family p.reserve ∪ family p.order = P ∧ ∀ L ∈ family p.reserve,
    Disjoint L I ∧ ∀ M ∈ family p.reserve, L ≠ M → Disjoint L M)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true ⟨eq,fun L l => ⟨?_,(matchR L l).2⟩⟩,peelMono _ sub _ _ bound ok⟩
  apply disjoint_left.mpr
  intro x xl xu
  exact disjoint_left.mp dis xu (mem_biUnion.mpr ⟨L,l,xl⟩)
end EFLM31Five

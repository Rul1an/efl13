module
public import EFL13.M31Five.Monotone
public import EFL13.M31One.Check
@[expose] public section
namespace EFLM31Five
open Finset EFL13Geometry EFLThreeFivesM25 EFLM34Overlap EFLMixedPairs
attribute [local instance 2500] Finset.decidableDforallFinset
structure Rule where
  inside : Line
  plan : FivePlan
def Rule.applies (r : Rule) (U : Line) := decide (r.inside ⊆ U ∧ Disjoint U ((family r.plan.reserve).biUnion id))
def eligible (P : Family) (U : Line) := (∀ L ∈ P, ¬ L ⊆ U) ∧
  ∀ x : Point, x ∉ U → 5 ≤ (crossSites P U x).card + EFLM31Five.tripBudget P U x
instance (P : Family) (U : Line) : Decidable (eligible P U) := by unfold eligible;infer_instance
def fiveChoices : Family := (univ : Line).powersetCard 5
def proofTest (P : Family) (rs : List Rule) :=
  decide (∀ x : Point, deg P x ≤ 8) && rs.all (fun r => r.plan.ok P r.inside) &&
    decide (∀ U ∈ fiveChoices, (rs.any (fun r => r.applies U) || !decide (eligible P U)) = true)
def modelWorks (P : Family) := ∀ Q : Family, EFLLeeg15.Lineair Q → ∀ U ∈ Q, U.card = 5 →
  (∀ M ∈ Q, M ≠ U → M.card ≤ 3) → count Q 3 ≤ 22 → pairs Q = P → EFL13Completion.Colorable Q
theorem rules_sound (P : Family) (rs : List Rule) (ok : proofTest P rs = true) : modelWorks P := by
  obtain ⟨mid,passed⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨small,plans⟩ := Bool.and_eq_true_iff.mp mid
  intro Q g U u five short few de
  have elig : eligible P U := by
    constructor
    · intro L l sub
      have old := mem_filter.mp (de ▸ l : L ∈ pairs Q)
      have ne : L ≠ U := by intro e;rw [e,five] at old;obtain ⟨_,bad⟩ := old;contradiction
      have h := g.linear L old.1 U u ne
      rw [inter_eq_left.mpr sub,old.2] at h;omega
    · intro x outside
      exact de ▸ outside_need g u five short outside
  have choice : U ∈ fiveChoices := mem_powersetCard.mpr ⟨subset_univ _,five⟩
  have hits := (of_decide_eq_true passed : ∀ U ∈ fiveChoices, (rs.any (fun r => r.applies U) || !decide (eligible P U)) = true) U choice
  simp only [elig,decide_true,Bool.not_true,Bool.or_false] at hits
  obtain ⟨r,rr,ap⟩ := List.any_eq_true.mp hits
  obtain ⟨inside,dis⟩ := (of_decide_eq_true ap : r.inside ⊆ U ∧ Disjoint U ((family r.plan.reserve).biUnion id))
  exact r.plan.sound g u five short few P de (plan_mono _ _ inside (of_decide_eq_true small) dis (List.all_eq_true.mp plans r rr))
end EFLM31Five

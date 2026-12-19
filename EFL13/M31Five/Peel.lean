module
public import EFL13.M31Five.Degrees
@[expose] public section
namespace EFLM31Five
open Finset EFL13Geometry EFLThreeFivesM25 EFLM34Overlap EFLMixedPairs
structure FivePlan where
  reserve : List Edge
  order : List Edge

attribute [local instance 2500] Finset.decidableDforallFinset

def FivePlan.ok (p : FivePlan) (P : Family) (U : Line) : Bool :=
  let B := family p.reserve
  decide (B ∪ family p.order = P ∧ ∀ L ∈ B, Disjoint L U ∧ ∀ M ∈ B, L ≠ M → Disjoint L M) &&
    peelOK (EFLM31Five.tripBudget P U) (U ∪ B.biUnion id) p.order

theorem FivePlan.sound {Q : Family} (g : EFLLeeg15.Lineair Q) {U : Line} (u : U ∈ Q)
    (cardU : U.card = 5) (short : ∀ M ∈ Q, M ≠ U → M.card ≤ 3) (few : count Q 3 ≤ 22)
    (p : FivePlan) (P : Family) (eq : pairs Q = P) (good : p.ok P U = true) : EFL13Completion.Colorable Q := by
  let B := family p.reserve
  let G := family p.order
  let T := Q.filter (·.card = 3)
  let s := U ∪ B.biUnion id
  obtain ⟨sel,ok⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨pairsEq,matching⟩ := (of_decide_eq_true sel : B ∪ G = P ∧ ∀ L ∈ B, Disjoint L U ∧ ∀ M ∈ B, L ≠ M → Disjoint L M)
  have small (x : Point) : deg T x ≤ EFLM31Five.tripBudget P U x := by
    have d := degrees g u cardU short x
    rw [eq] at d
    change deg P x + 2 * deg T x + 4 * (decide (x∈U)).toNat = 12 at d
    unfold EFLM31Five.tripBudget;omega
  have TT := EFLOddLines.triples_twelve T (fun L l M m => g.linear L (mem_filter.mp l).1 M (mem_filter.mp m).1)
    (fun L l => (mem_filter.mp l).2) few
  have C := peel_color T _ small s (EFL13Pencils.join TT (EFL13Pencils.own (show ({s} : Family).card ≤ 1 by simp))) p.order ok
  have gp : PairGraph (B ∪ G) := by rw [pairsEq,← eq]; exact fun _ l => (mem_filter.mp l).2
  apply split_support Q T G (insert U B) s _ _ _ _ C
  · intro L l
    by_cases two : L.card = 2
    · have pair : L ∈ B ∪ G := by rw [pairsEq,← eq]; exact mem_filter.mpr ⟨l,two⟩
      rcases mem_union.mp pair with b | r
      · exact .inr (.inr (mem_insert_of_mem b))
      · exact .inr (.inl r)
    · by_cases three : L.card = 3
      · exact .inl (mem_filter.mpr ⟨l,three⟩)
      · have eqU : L = U := by
          by_contra ne
          have hi := short L l ne
          have lo := g.size L l
          omega
        exact .inr (.inr (mem_insert.mpr (.inl eqU)))
  · intro L l
    rcases mem_insert.mp l with rfl | b
    · exact subset_union_left
    · exact fun x h => mem_union_right _ (mem_biUnion.mpr ⟨L,b,h⟩)
  · intro L l M m ne
    rcases mem_insert.mp l with e | a <;> rcases mem_insert.mp m with f | b
    · exact False.elim (ne (e.trans f.symm))
    · subst L; exact (matching _ b).1.symm
    · subst M; exact (matching _ a).1
    · exact (matching _ a).2 _ b ne
  · intro L l e
    have same := congrArg Finset.card e
    have up : U.card ≤ s.card := card_le_card subset_union_left
    rcases mem_union.mp l with t | r
    · have three := (mem_filter.mp t).2; omega
    · have two := gp L (mem_union_right _ r); omega
end EFLM31Five

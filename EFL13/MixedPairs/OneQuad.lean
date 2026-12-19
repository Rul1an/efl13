module
public import EFL13.MixedPairs.Peel
public import EFL13.BuitenGewicht24
@[expose] public section

namespace EFLMixedPairs
open Finset EFL13Geometry EFLThreeFivesM25 EFLM34Overlap

def oddSites (P : Family) : Line := univ.filter (fun x => deg P x % 2 = 1)
def tripBudget (P : Family) (x : Point) := (12 - deg P x - 3*(decide (x ∈ oddSites P)).toNat)/2

theorem one_quad_degrees {Q : Family} (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4)
    {U : Line} (one : Q.filter (·.card = 4) = {U}) (x : Point) :
    deg (pairs Q) x + 2 * deg (Q.filter (·.card = 3)) x + 3 * (decide (x ∈ U)).toNat = 12 := by
  have raw := EFLLeeg15.graadL g x
  change (∑ L ∈ incident Q x, (L.card - 1)) = 12 at raw
  rw [m24_sum_rank (A := incident Q x) (fun L h => ⟨g.size L (mem_filter.mp h).1,cap L (mem_filter.mp h).1⟩) (· - 1)] at raw
  have form (k : Nat) : (m24_atRank (incident Q x) k).card = deg (Q.filter (·.card = k)) x := by
    simp [deg,incident,m24_atRank,filter_filter,and_comm]
  rw [form,form,form,one] at raw
  have q : deg {U} x = (decide (x ∈ U)).toNat := by
    by_cases h : x ∈ U
    · have eq : incident {U} x = {U} := by ext z; simp [incident]; rintro rfl; exact h
      simp [deg,eq,h]
    · have eq : incident {U} x = ∅ := by apply eq_empty_iff_forall_notMem.mpr; intro z m; obtain ⟨m,hit⟩ := mem_filter.mp m; obtain rfl := mem_singleton.mp m; exact h hit
      simp [deg,eq,h]
  rw [q] at raw
  change deg (pairs Q) x * 1 + deg (Q.filter (·.card = 3)) x * 2 + (decide (x ∈ U)).toNat * 3 = 12 at raw
  omega

theorem quad_is_odd {Q : Family} (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4)
    {U : Line} (one : Q.filter (·.card = 4) = {U}) : oddSites (pairs Q) = U := by
  ext x
  simp only [oddSites,mem_filter,mem_univ,true_and]
  have h := one_quad_degrees g cap one x
  by_cases a : x ∈ U <;> simp [a] at h ⊢ <;> omega

structure QuadPlan where
  edges : List Edge
  reserve : List Edge
  order : List Edge

attribute [local instance 2500] Finset.decidableDforallFinset

def QuadPlan.ok (p : QuadPlan) : Bool :=
  let P := family p.edges
  let U := oddSites P
  let B := family p.reserve
  decide (B ∪ family p.order = P ∧ ∀ L ∈ B, Disjoint L U ∧ ∀ M ∈ B, L ≠ M → Disjoint L M) &&
    peelOK (tripBudget P) (U ∪ B.biUnion id) p.order

theorem QuadPlan.sound {Q : Family} (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4)
    (one : count Q 4 = 1) (few : count Q 3 ≤ 22) (p : QuadPlan) (eq : pairs Q = family p.edges)
    (good : p.ok = true) : EFL13Completion.Colorable Q := by
  obtain ⟨U,uu⟩ := card_eq_one.mp one
  have Uin : U ∈ Q.filter (·.card = 4) := uu ▸ mem_singleton_self U
  have cardU := (mem_filter.mp Uin).2
  have odd := quad_is_odd g cap uu
  let P := family p.edges
  let B := family p.reserve
  let G := family p.order
  let T := Q.filter (·.card = 3)
  let s := U ∪ B.biUnion id
  change pairs Q = P at eq
  obtain ⟨pre,ok⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨pairsEq,matching⟩ := (of_decide_eq_true pre : B ∪ G = P ∧ ∀ L ∈ B, Disjoint L (oddSites P) ∧ ∀ M ∈ B, L ≠ M → Disjoint L M)
  have oddP : oddSites P = U := (congrArg oddSites eq).symm.trans odd
  rw [oddP] at matching ok
  have small (x) : deg T x ≤ tripBudget P x := by
    have d := one_quad_degrees g cap uu x
    unfold tripBudget; rw [oddP]; change pairs Q = P at eq; rw [eq] at d
    change deg P x + 2 * deg T x + 3 * _ = 12 at d
    omega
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
      · have d := cap L l; have low := g.size L l
        have m : L ∈ Q.filter (·.card = 4) := mem_filter.mpr ⟨l,by omega⟩
        rw [uu] at m
        exact .inr (.inr (mem_insert.mpr (.inl (mem_singleton.mp m))))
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
end EFLMixedPairs

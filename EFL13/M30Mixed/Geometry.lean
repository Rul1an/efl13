module
public import EFL13.M30Mixed.Peel
public import EFL13.QuadHall.Normal
@[expose] public section

namespace EFLM30Mixed
open Finset EFL13Geometry EFLThreeFivesM25 EFLMixedPairs EFLM31One EFLM36Census EFL13M32Pairs

/-- Each point of U uses a distinct line from an outside point x. -/
theorem outside_need {Q K : Family} (g : EFLLeeg15.Lineair Q)
    (sk : Q.filter (fun L => L.card ≠ 3) = K) {U : Line} (u : U ∈ Q) {x : Fin 13} (out : x ∉ U) :
    U.card ≤ (touches (incident K x) U).card + budget K x := by
  let T := EFLM30Two.threeLines Q
  let N := touches (incident K x) U ∪ incident T x
  have bound : U.card ≤ N.card := by
    apply LL.countVia _ _ (fun a M => a ∈ M)
    · intro a au
      obtain ⟨M,old,xm,am⟩ := g.cover x a (fun eq => out (eq ▸ au))
      refine ⟨M,?_,am⟩
      by_cases h : M.card = 3
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨old,h⟩,xm⟩)
      · have mk : M ∈ K := sk ▸ mem_filter.mpr ⟨old,h⟩
        exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mk,xm⟩,a,mem_inter.mpr ⟨au,am⟩⟩)
    · intro a au b bu M h am bm
      have hM : M ∈ Q ∧ x ∈ M := by
        rcases mem_union.mp h with k | t
        · obtain ⟨mk,xm⟩ := mem_filter.mp (mem_filter.mp k).1
          rw [← sk] at mk
          exact ⟨(mem_filter.mp mk).1,xm⟩
        · obtain ⟨mt,xm⟩ := mem_filter.mp t
          exact ⟨(mem_filter.mp mt).1,xm⟩
      by_contra diff
      exact out (EFLLeeg15.uniekL g hM.1 u diff am bm au bu ▸ hM.2)
  exact (bound.trans (card_union_le _ _)).trans_eq (congrArg (_ + ·) (triple_degree g sk x))

/-- With one four-point line and rank at most five, all other odd contributions
to the degree identity come from pair lines. -/
theorem forced_quad {Q : Family} (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    {U : Line} (one : Q.filter (·.card = 4) = {U}) : oddSites (pairs Q) = U := by
  ext x
  let S := incident Q x
  have terms (L) (m : L ∈ S) :
      (L.card - 1) % 2 = ((if L.card = 2 then 1 else 0) + (if L.card = 4 then 1 else 0)) % 2 := by
    have old := (mem_filter.mp m).1
    have lo := g.size L old
    have hi := cap L old
    interval_cases L.card <;> decide
  have e : (∑ L ∈ S, (L.card-1)) % 2 =
      (∑ L ∈ S, ((if L.card = 2 then 1 else 0) + (if L.card = 4 then 1 else 0))) % 2 := by
    rw [sum_nat_mod,sum_congr rfl terms,← sum_nat_mod]
  have two : S.filter (·.card=2) = incident (pairs Q) x := by
    ext L; simp [S,incident,pairs,and_comm,and_left_comm]
  have four : S.filter (·.card=4) = incident {U} x := by
    rw [← one]
    ext L; simp [S,incident,and_comm,and_left_comm]
  have tot := EFLLeeg15.graadL g x
  change (∑ L ∈ S, (L.card - 1)) = 12 at tot
  rw [tot,sum_add_distrib,sum_boole,sum_boole,two,four] at e
  change (x ∈ univ.filter (fun y => deg (pairs Q) y % 2 = 1)) ↔ x ∈ U
  rw [mem_filter]
  simp only [mem_univ,true_and,deg,incident]
  by_cases h : x ∈ U <;> simp [incident,filter_singleton,h] at e ⊢ <;> omega

end EFLM30Mixed

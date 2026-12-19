module
public import EFL13.MixedPairs.OneQuad
@[expose] public section
namespace EFLM31Five
open Finset EFL13Geometry EFLThreeFivesM25 EFLM34Overlap EFLMixedPairs
def tripBudget (P : Family) (U : Line) (x : Point) := (12-deg P x-4*(decide (x∈U)).toNat)/2
def crossSites (P : Family) (U : Line) (x : Point) := U.filter (fun a => ({x,a} : Line) ∈ P)

theorem degrees {Q : Family} (g : EFLLeeg15.Lineair Q) {U : Line} (u : U ∈ Q) (five : U.card = 5)
    (short : ∀ M ∈ Q, M ≠ U → M.card ≤ 3) (x : Point) :
    deg (pairs Q) x + 2*deg (Q.filter (·.card = 3)) x + 4*(decide (x∈U)).toNat = 12 := by
  let S := incident Q x
  have raw := EFLLeeg15.graadL g x
  change (∑ M ∈ S, (M.card-1)) = 12 at raw
  have split : (∑ M ∈ S, (M.card-1)) =
      (∑ M ∈ S, (if M.card = 2 then 1 else 0)) +
      (∑ M ∈ S, (if M.card = 3 then 2 else 0)) +
      (∑ M ∈ S, (if M = U then 4 else 0)) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro M m
    have old := (mem_filter.mp m).1
    by_cases eq : M = U
    · simp [eq,five]
    · have lo := g.size M old
      have hi := short M old eq
      rcases (show M.card = 2 ∨ M.card = 3 by omega) with sz | sz <;> simp [eq,sz]
  rw [split] at raw
  have two : S.filter (·.card = 2) = incident (pairs Q) x := by ext M;simp [S,incident,pairs,and_comm,and_left_comm]
  have three : S.filter (·.card = 3) = incident (Q.filter (·.card = 3)) x := by ext M;simp [S,incident,and_comm,and_left_comm]
  simp only [sum_boole,Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul] at raw
  have single : (S.filter (· = U)).card = (decide (x ∈ U)).toNat := by
    by_cases xu : x ∈ U
    · have h : S.filter (· = U) = {U} := by ext M;simp [S,incident];rintro rfl;exact ⟨u,xu⟩
      simp [h,xu]
    · have h : S.filter (· = U) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro M m
        obtain ⟨ms,rfl⟩ := mem_filter.mp m
        exact xu (mem_filter.mp ms).2
      simp [h,xu]
  rw [two,three,single] at raw
  unfold deg
  rw [Nat.mul_comm 2, Nat.mul_comm 4]
  exact_mod_cast raw

theorem outside_need {Q : Family} (g : EFLLeeg15.Lineair Q) {U : Line} (u : U ∈ Q) (five : U.card = 5)
    (short : ∀ M ∈ Q, M ≠ U → M.card ≤ 3) {x : Point} (out : x ∉ U) :
    5 ≤ (crossSites (pairs Q) U x).card + tripBudget (pairs Q) U x := by
  let C := crossSites (pairs Q) U x
  let T := Q.filter (·.card = 3)
  have bound : (U \ C).card ≤ (incident T x).card := by
    apply LL.countVia _ _ (fun a M => a ∈ M)
    · intro a m
      obtain ⟨au,ac⟩ := mem_sdiff.mp m
      have ne : x ≠ a := fun e => out (e ▸ au)
      obtain ⟨M,old,xm,am⟩ := g.cover x a ne
      have hi := short _ old (fun e => out (e ▸ xm))
      have lo := g.size _ old
      have two : M.card ≠ 2 := by
        intro sz
        have sub : ({x,a} : Line) ⊆ M := insert_subset xm (singleton_subset_iff.mpr am)
        have eq : ({x,a} : Line) = M := eq_of_subset_of_card_le sub (by simp [sz,ne])
        exact ac (mem_filter.mpr ⟨au,eq ▸ (mem_filter.mpr ⟨old,sz⟩ : M ∈ pairs Q)⟩)
      exact ⟨M,mem_filter.mpr ⟨mem_filter.mpr ⟨old,by omega⟩,xm⟩,am⟩
    · intro a ha b hb M hm am bm
      have ms := (mem_filter.mp (mem_filter.mp hm).1)
      have cap := g.linear M ms.1 U u (fun e => by rw [e,five] at ms;obtain ⟨_,bad⟩ := ms;contradiction)
      exact card_le_one.mp cap a (mem_inter.mpr ⟨am,(mem_sdiff.mp ha).1⟩) b (mem_inter.mpr ⟨bm,(mem_sdiff.mp hb).1⟩)
  have eq := degrees g u five short x
  have sub : C ⊆ U := filter_subset _ _
  rw [card_sdiff_of_subset sub,five] at bound
  change 5-C.card ≤ deg T x at bound
  change 5 ≤ C.card + _
  unfold tripBudget
  change deg (pairs Q) x + 2 * deg T x + 4 * (decide (x ∈ U)).toNat = 12 at eq
  simp [out] at eq ⊢
  omega
end EFLM31Five

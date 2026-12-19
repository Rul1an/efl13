module
public import EFL13.M33Three.RidgeFour
public import EFL13.M33Three.Tri345Close
@[expose] public section
namespace EFL13M33Three.Tri345
open EFL13Geometry EFL13Completion Outside Outside.Regular Finset

def threeTypes := FourRepair.fourTypes.filter (fun k => decide (k ≠ (3,4,5)))

theorem exact_three : threeTypes = [(2,4,5),(3,3,5),(3,4,4)] := by
  decide +kernel

def Rest (Q : Family) :=
  (∀ a, degree Q a ≠ 6) ∧
  (∀ a b, a ≠ b → degree Q a = 5 → degree Q b = 5 →
      ¬ ∃ U ∈ tri Q, a ∈ U ∧ b ∈ U) ∧
  125 ≤ energy Q ∧ ∃ T ∈ tri Q, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a,b,c} ∧
    (degree Q a,degree Q b,degree Q c) ∈ threeTypes ∧
    (∀ L ∈ tri Q, (∑ p ∈ L, degree Q p) ≤ ∑ p ∈ T, degree Q p) ∧
    (EFL13M33Three.Outside.away Q T).card ≤ 4

set_option maxHeartbeats 600000 in
theorem cut {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (cov : Covers Q) (r : Last.Remainder Q) (no : ¬ Colorable Q) : Rest Q := by
  obtain ⟨none,few,le,T,m,i,j,k,ij,ik,jk,eq,h,best,small⟩ := FourRepair.cut lin t sz cap cov r no
  refine ⟨none,few,le,T,m,i,j,k,ij,ik,jk,eq,List.mem_filter.mpr ⟨h,decide_eq_true ?_⟩,best,small⟩
  intro hit
  simp only [Prod.mk.injEq] at hit
  have rev : T = {k,j,i} := by rw [eq,pair_comm j k,insert_comm i k,pair_comm i j]
  exact no (colour345 lin t cov sz cap jk.symm ik.symm ij.symm rev m hit.2.2 hit.2.1 hit.1)

theorem suffice {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (cov : Covers Q) (pending : Rest Q → Colorable Q) : Colorable Q := by
  by_contra no
  exact no (pending (cut lin t sz cap cov (Last.required lin sz cov cap t no) no))
end EFL13M33Three.Tri345

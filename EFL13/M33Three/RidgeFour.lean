module
public import EFL13.M33Three.FourRepairAtlas
public import EFL13.M33Three.FourRepairClose
public import EFL13.M33Three.RidgeFive
@[expose] public section
namespace EFL13M33Three.FourRepair
open EFL13Geometry EFL13Completion Outside Outside.Regular Finset

theorem colour444 {Q : Family} (lin : Linear Q) (t : count Q 3 = 13) (cov : Covers Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a b c : Fin 13} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {T : Line} (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (da : degree Q a = 4) (db : degree Q b = 4) (dc : degree Q c = 4) :
    Colorable Q :=
  close444 lin t cov sz cap ab ac bc eq ht da db dc
    (NineSplit.Rise444.core444 lin t sz cap ab ac bc eq ht da db dc)

def fourTypes := NineSplit.fiveTypes.filter (fun k => decide (k ≠ (4,4,4)))

theorem exact_four : fourTypes = [(2,4,5),(3,3,5),(3,4,4),(3,4,5)] := by
  decide +kernel

def Rest (Q : Family) :=
  (∀ a, degree Q a ≠ 6) ∧
  (∀ a b, a ≠ b → degree Q a = 5 → degree Q b = 5 →
      ¬ ∃ U ∈ tri Q, a ∈ U ∧ b ∈ U) ∧
  125 ≤ energy Q ∧ ∃ T ∈ tri Q, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a,b,c} ∧
    (degree Q a,degree Q b,degree Q c) ∈ fourTypes ∧
    (∀ L ∈ tri Q, (∑ p ∈ L, degree Q p) ≤ ∑ p ∈ T, degree Q p) ∧
    (EFL13M33Three.Outside.away Q T).card ≤ 4

set_option maxHeartbeats 600000 in
theorem cut {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (cov : Covers Q) (r : Last.Remainder Q) (no : ¬ Colorable Q) : Rest Q := by
  obtain ⟨none,few,le,T,m,i,j,k,ij,ik,jk,eq,h,best,small⟩ := NineSplit.cut lin t sz cap r no
  refine ⟨none,few,le,T,m,i,j,k,ij,ik,jk,eq,List.mem_filter.mpr ⟨h,decide_eq_true ?_⟩,best,small⟩
  intro hit
  simp only [Prod.mk.injEq] at hit
  exact no (colour444 lin t cov sz cap ij ik jk eq m hit.1 hit.2.1 hit.2.2)

theorem suffice {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (cov : Covers Q) (pending : Rest Q → Colorable Q) : Colorable Q := by
  by_contra no
  exact no (pending (cut lin t sz cap cov (Last.required lin sz cov cap t no) no))
end EFL13M33Three.FourRepair

module
public import EFL13.M33Three.TwoTripleCentres
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Finset

/-- At the sharp 15-triple boundary the three heavy points each induce a perfect
matching of the ten remaining points, and every triple has one heavy point. -/
theorem fifteen_structure {Q : Family} (lin : Linear Q) (t : count Q 3 = 15)
    (absent : ¬ Linked Q 3) : let H := highPoints Q 3
    H.card = 3 ∧ (∀ p ∈ H, degree Q p = 5) ∧ (∀ p ∈ Hᶜ, degree Q p = 3) ∧
    ∀ T ∈ tri Q, (H ∩ T).card = 1 := by
  let H := highPoints Q 3
  obtain ⟨low,high,heavy,each,total⟩ := high_point_bounds lin 3 absent
  change 2 * count Q 3 ≤ 3 * (13-H.card) at low
  change 3 * count Q 3 ≤ H.card * ((13-H.card)/2) + 3 * (13-H.card) at high
  have B : H.card ≤ 13 := card_le_univ _
  let j : Fin 14 := ⟨H.card,by omega⟩
  have table : ∀ i : Fin 14, 30 ≤ 3*(13-i.val) →
      45 ≤ i.val*((13-i.val)/2)+3*(13-i.val) → i.val=3 := by decide +kernel
  have hc : H.card = 3 := table j (by change 30 ≤ 3*(13-H.card); omega)
    (by change 45 ≤ H.card*((13-H.card)/2)+3*(13-H.card); omega)
  have hc' : Hᶜ.card = 10 := by rw [card_compl,hc]; rfl
  have upper (p) (hp : p ∈ H) : degree Q p ≤ 5 := by
    have h := heavy p hp
    change degree Q p ≤ (13-H.card)/2 at h
    rwa [hc] at h
  have lower (p) (hp : p ∈ Hᶜ) : degree Q p ≤ 3 := by
    by_contra! h
    exact mem_compl.mp hp (mem_filter.mpr ⟨mem_univ _,h⟩)
  have u := sum_le_sum upper
  have v := sum_le_sum lower
  have su : (∑ _p ∈ H, 5 : ℕ) = 15 := by simp [hc]
  have sv : (∑ _p ∈ Hᶜ, 3 : ℕ) = 30 := by simp [hc']
  rw [su] at u
  rw [sv] at v
  have split := sum_add_sum_compl H (degree Q)
  rw [total,t] at split
  have eqU : (∑ p ∈ H, degree Q p) = 15 := by omega
  have eqV : (∑ p ∈ Hᶜ, degree Q p) = 30 := by omega
  refine ⟨hc,(sum_eq_sum_iff_of_le upper).mp (eqU.trans su.symm),
    (sum_eq_sum_iff_of_le lower).mp (eqV.trans sv.symm),?_⟩
  apply (sum_eq_sum_iff_of_le each).mp
  rw [← incidence]
  change (∑ p ∈ H, degree Q p) = _
  rw [eqU,sum_const,smul_eq_mul,mul_one]
  exact t.symm
end EFL13M33Three.Outside

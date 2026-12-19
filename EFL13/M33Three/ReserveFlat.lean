module
public import EFL13.M33Three.ReserveEnergy
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}

def Flat (Q : Family) := ∀ T ∈ tri Q, (∑ p ∈ T, degree Q p) ≤ 10

theorem flat_energy (t : count Q 3 = 13) (flat : Flat Q) : energy Q ≤ 130 := by
  have le := sum_le_sum flat
  change (tri Q).card = 13 at t
  rwa [all_scores,sum_const,smul_eq_mul,t] at le

theorem sum39 (Q : Family) (t : count Q 3 = 13) : ∑ p, degree Q p = 39 := by
  rw [incidence]
  simp only [univ_inter]
  have three (T) (ht : T ∈ tri Q) : T.card = 3 := (mem_filter.mp ht).2
  change (tri Q).card = 13 at t
  rw [sum_congr rfl three,sum_const,smul_eq_mul,t]

theorem outside_star (lin : Linear Q) (t : count Q 3 = 13)
    (flat : Flat Q) (p : Fin 13) (pos : 0 < degree Q p) :
    39 + degree Q p * degree Q p ≤
      (∑ q ∈ (support Q p)ᶜ, degree Q q) + 11 * degree Q p := by
  let G := (tri Q).filter (p ∈ ·)
  have size : G.card = degree Q p := rfl
  have dis (L) (h : L ∈ G) (M) (j : M ∈ G) (ne : L ≠ M) : Disjoint (L.erase p) (M.erase p) :=
    punctured_disjoint lin p (mem_filter.mp (mem_filter.mp h).1).1
      (mem_filter.mp (mem_filter.mp j).1).1 (mem_filter.mp h).2 (mem_filter.mp j).2 ne
  have eq : (support Q p).erase p = G.biUnion (fun L => L.erase p) := by
    ext x; simp only [support,G,mem_erase,mem_biUnion,id_eq]; grind
  have le (T) (ht : T ∈ G) : degree Q p + (∑ q ∈ T.erase p, degree Q q) ≤ 10 := by
    rw [add_sum_erase _ _ (mem_filter.mp ht).2]
    exact flat T (mem_filter.mp ht).1
  obtain ⟨L,hL⟩ := card_pos.mp (show 0 < G.card by rwa [size])
  have pin : p ∈ support Q p := mem_biUnion.mpr ⟨L,hL,(mem_filter.mp hL).2⟩
  have tot := sum_add_sum_compl (support Q p) (degree Q)
  rw [sum39 Q t,← add_sum_erase _ _ pin,eq,sum_biUnion dis] at tot
  have bd := sum_le_sum le
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,size] at bd
  omega

theorem tangent (lin : Linear Q) (B : Line) :
    5 * (∑ x ∈ B, degree Q x) ≤ (∑ x ∈ B, degree Q x * degree Q x) + B.card * 6 ∧
    9 * (∑ x ∈ B, degree Q x) ≤ (∑ x ∈ B, degree Q x * degree Q x) + B.card * 20 := by
  have aux (k c : ℕ) (point : ∀ n : ℕ, n ≤ 6 → k * n ≤ n * n + c) :
      k * (∑ x ∈ B, degree Q x) ≤ (∑ x ∈ B, degree Q x * degree Q x) + B.card * c := by
    have le := sum_le_sum (s:=B) (fun x _ => point _ (degree_le_six lin x))
    rwa [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at le
  constructor
  · apply aux; intro n h; have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · apply aux; intro n h; have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
end EFL13M33Three.Outside.Regular.Reserve

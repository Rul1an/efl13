module
public import EFL13.M26One.M28
@[expose] public section

namespace EFLOddLines
open EFL13Geometry EFLThreeFivesM25 Finset

/-- If every nonpair has odd size, every vertex has even pair degree. -/
theorem even_degree_at {Q : Family} (g : EFLLeeg15.Lineair Q)
    (x : Fin 13) (oddSize : ∀ L ∈ Q, x ∈ L → L.card ≠ 2 → L.card % 2 = 1) :
    deg (Q.filter (·.card = 2)) x % 2 = 0 := by
  let row := incident Q x
  have eq : ∑ L ∈ row, (L.card - 1) =
      (row.filter (·.card = 2)).card + 2 * ∑ L ∈ row, ((L.card - 1) / 2) := by
    have split (L : Line) (hl : L ∈ row) :
        L.card - 1 = (if L.card = 2 then 1 else 0) + 2 * ((L.card - 1) / 2) := by
      have lq := (mem_filter.mp hl).1
      have sz := g.size L lq
      by_cases two : L.card = 2
      · simp [two]
      · have := oddSize L lq (mem_filter.mp hl).2 two
        simp only [two, ite_false, zero_add]
        omega
    rw [sum_congr rfl split,sum_add_distrib,← sum_filter,← mul_sum,sum_const]
    simp
  have reorder : row.filter (·.card = 2) = incident (Q.filter (·.card = 2)) x := by
    simp [row,incident,filter_filter,and_comm]
  rw [reorder] at eq
  have tot : (∑ L ∈ row, (L.card - 1)) = 12 := EFLLeeg15.graadL g x
  change (incident (Q.filter (·.card = 2)) x).card % 2 = 0
  omega

theorem even_degree {Q : Family} (g : EFLLeeg15.Lineair Q)
    (oddSize : ∀ L ∈ Q, L.card ≠ 2 → L.card % 2 = 1) (x : Fin 13) :
    deg (Q.filter (·.card = 2)) x % 2 = 0 :=
  even_degree_at g x (fun L hl _ => oddSize L hl)

/-- A vertex of pair degree d and its d neighbours account for at least 3d
pair incidences in a graph whose degrees are even. -/
theorem thrice_degree {G : Family} (gp : PairGraph G) (even : ∀ x, deg G x % 2 = 0)
    (x : Fin 13) : 3 * deg G x ≤ 2 * G.card := by
  have two (y : Fin 13) (hy : y ∈ around G x) : 2 ≤ deg G y := by
    have ed : ({x,y} : Line) ∈ G := ((mem_filter.mp hy).2).2
    have pos : 0 < (incident G y).card :=
      card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨ed,by simp⟩⟩
    change 0 < deg G y at pos
    have := even y
    omega
  have lower := sum_le_sum two
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_around gp] at lower
  have base := EFLShortQuadNine.double_count G (fun _ => 1)
  have every (L : Line) (hl : L ∈ G) : (∑ _y ∈ L, 1) = 2 := by simpa using gp L hl
  rw [sum_congr rfl every,sum_const,nsmul_eq_mul,Nat.cast_id] at base
  have total : (∑ z : Fin 13, deg G z) = 2 * G.card := by
    simpa [deg,incident,EFLShortQuadNine.star,mul_comm] using base
  have b := sum_le_sum_of_subset (subset_univ (insert x (around G x))) (f := deg G)
  rw [sum_insert (by simp [around]),total] at b
  omega

theorem six_no_star {Q : Family} (g : EFLLeeg15.Lineair Q)
    (oddSize : ∀ L ∈ Q, L.card ≠ 2 → L.card % 2 = 1) (p6 : count Q 2 ≤ 6) (x : Fin 13) :
    deg (Q.filter (·.card = 2)) x ≤ 4 := by
  have b := thrice_degree (G := Q.filter (·.card = 2))
    (fun L h => (mem_filter.mp h).2) (even_degree g oddSize) x
  change (Q.filter (·.card = 2)).card ≤ 6 at p6
  omega

end EFLOddLines

module
public import EFL13.M32.HubGeometry
@[expose] public section

namespace EFL13M32Pairs
open Finset EFL13Geometry EFLThreeFivesM25

/-- At equality all neighbours have degree two, and all other vertices are isolated. -/
theorem extremal_geometry {G : Family} (gp : PairGraph G)
    (even : ∀ z, deg G z % 2 = 0) {x : Fin 13} (tight : 3 * deg G x = 2 * G.card) :
    (around G x).card = deg G x ∧ (∀ y ∈ around G x, deg G y = 2) ∧
      ∀ y, y ≠ x → y ∉ around G x → deg G y = 0 := by
  let N := around G x
  have ns : N.card = deg G x := card_around gp x
  have low (y : Fin 13) (hy : y ∈ N) : 2 ≤ deg G y := by
    have ed : ({x,y} : Line) ∈ G := ((mem_filter.mp hy).2).2
    have pos : 0 < (incident G y).card :=
      card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨ed,by simp⟩⟩
    change 0 < deg G y at pos
    have := even y
    omega
  have xn : x ∉ N := by simp [N,around]
  have up := sum_le_sum_of_subset (subset_univ (insert x N)) (f := deg G)
  rw [sum_insert xn,total_degree gp,← tight] at up
  refine ⟨ns,?_,?_⟩
  · intro y hy
    have lo := sum_le_sum (s := N.erase y) (f := fun _ => 2)
      (fun z hz => low z (mem_of_mem_erase hz))
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hy,ns] at lo
    have b := sum_erase_add N (deg G) hy
    have c := low y hy
    omega
  · intro y yx yn
    have no : y ∉ insert x N := fun h => (mem_insert.mp h).elim yx yn
    have b := sum_le_sum_of_subset (subset_univ (insert y (insert x N))) (f := deg G)
    rw [sum_insert no,sum_insert xn,total_degree gp,← tight] at b
    have lo := sum_le_sum low
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,ns] at lo
    omega

end EFL13M32Pairs

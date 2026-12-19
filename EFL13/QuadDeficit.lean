module
public import EFL13.ThreeFives25.Graph
@[expose] public section

namespace EFLQuadDeficit
open Finset EFL13Geometry EFLThreeFivesM25

/-- A pair graph of total point deficiency at most twelve has an edge whose
endpoints leave a free colour after precolouring the four-point lines. -/
theorem light {P : Family} (gp : PairGraph P) (pop : P.Nonempty)
    (e : Fin 13 → ℕ) (budget : ∑ x, e x ≤ 12) (limit : ∀ x, deg P x ≤ 3 * e x) :
    ∃ x y : Fin 13, x ≠ y ∧ ({x,y} : Line) ∈ P ∧
      deg P x + deg P y ≤ 6 + e x + e y := by
  classical
  by_contra! heavy
  let A : Line := univ.filter (fun x => 0 < deg P x)
  have active {x : Fin 13} : x ∈ A ↔ 0 < deg P x := by simp [A]
  have neighbor {x y : Fin 13} (h : y ∈ around P x) :
      y ≠ x ∧ ({x,y} : Line) ∈ P := by simpa [around] using h
  have inside (x : Fin 13) : around P x ⊆ A.erase x := by
    intro y hy
    obtain ⟨ne,mem⟩ := neighbor hy
    exact mem_erase.mpr ⟨ne,active.mpr (card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨mem,by simp⟩⟩)⟩
  have localSize {x : Fin 13} (hx : x ∈ A) : deg P x + 1 ≤ A.card := by
    have b := card_le_card (inside x)
    rw [card_around gp,card_erase_of_mem hx] at b
    have := card_pos.mpr ⟨x,hx⟩
    omega
  have positive {x : Fin 13} (hx : x ∈ A) : 1 ≤ e x := by
    have := active.mp hx
    have := limit x
    omega
  have total : ∑ x ∈ A, e x ≤ 12 :=
    (sum_le_sum_of_subset (subset_univ A)).trans budget
  have base {S : Line} (sub : S ⊆ A) : S.card ≤ ∑ x ∈ S, e x := by
    have b := sum_le_sum (fun x hx => positive (sub hx))
    simpa using b
  have single {x : Fin 13} (hx : x ∈ A) : A.card + e x ≤ 13 := by
    have b := base (erase_subset x A)
    rw [card_erase_of_mem hx] at b
    have h := sum_erase_add A e hx
    omega
  have upper {x : Fin 13} (hx : x ∈ A) : deg P x ≤ e x + 6 := by
    have := single hx
    have := localSize hx
    have := limit x
    omega
  obtain ⟨L,hl⟩ := pop
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp (gp L hl)
  have aa : a ∈ A := active.mpr (card_pos.mpr ⟨{a,b},mem_filter.mpr ⟨hl,by simp⟩⟩)
  have ba : b ∈ A := active.mpr (card_pos.mpr ⟨{a,b},mem_filter.mpr ⟨hl,by simp⟩⟩)
  have many : 7 ≤ A.card := by
    by_contra! small
    have bd {x : Fin 13} (hx : x ∈ A) : deg P x ≤ e x + 3 := by
      have := limit x
      have := localSize hx
      omega
    have := heavy a b ab hl
    have := bd aa
    have := bd ba
    omega
  obtain ⟨u,ua,one⟩ : ∃ u ∈ A, e u = 1 := by
    by_contra! no
    have h : ∑ _x ∈ A, 2 ≤ ∑ x ∈ A, e x := sum_le_sum (fun x hx => by
      have := positive hx
      have := no x hx
      omega)
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at h
    omega
  have high {x : Fin 13} (h : x ∈ around P u) : 3 ≤ e x ∧ 8 ≤ deg P x := by
    obtain ⟨ne,mem⟩ := neighbor h
    have := heavy u x ne.symm mem
    have := limit u
    have := limit x
    omega
  have non : (around P u).Nonempty := card_pos.mp (by rw [card_around gp]; exact active.mp ua)
  obtain ⟨x,hx⟩ := non
  have xa := mem_of_mem_erase (inside u hx)
  have ux := (neighbor hx).1
  have ex := high hx
  have two : 2 ≤ (around P u).card := by
    rw [card_around gp]
    have := heavy u x ux.symm (neighbor hx).2
    have := upper xa
    omega
  have more : ((around P u).erase x).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem hx]; omega)
  obtain ⟨y,hy⟩ := more
  have yx := ne_of_mem_erase hy
  have hy' := mem_of_mem_erase hy
  have ya := mem_of_mem_erase (inside u hy')
  have ey := high hy'
  have ya' : y ∈ A.erase x := mem_erase.mpr ⟨yx,ya⟩
  have b := base ((erase_subset y (A.erase x)).trans (erase_subset x A))
  rw [card_erase_of_mem ya',card_erase_of_mem xa] at b
  have := sum_erase_add A e xa
  have := sum_erase_add (A.erase x) e ya'
  have := localSize xa
  omega

end EFLQuadDeficit

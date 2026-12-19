module
public import EFL13.Geometry
@[expose] public section

namespace EFL13M33Three
open EFL13Geometry Finset

/-- Two distinct points determine at most one line. -/
private theorem determined {Q : Family} (lin : Linear Q) {p x : Fin 13} (ne : p ≠ x)
    {A B : Line} (a : A ∈ Q) (b : B ∈ Q) (pa : p ∈ A) (xa : x ∈ A)
    (pb : p ∈ B) (xb : x ∈ B) : A = B := by
  by_contra diff
  have two : ({p,x} : Line) ⊆ A ∩ B := by
    intro v hv
    rcases mem_insert.mp hv with h|h
    · exact h ▸ mem_inter.mpr ⟨pa,pb⟩
    · exact (mem_singleton.mp h) ▸ mem_inter.mpr ⟨xa,xb⟩
  have bound := card_le_card two
  have size : ({p,x} : Line).card = 2 := by simp [ne]
  have upper := lin A a B b diff
  omega

/-- The non-pivot parts of different triples at a pivot cannot meet. -/
theorem punctured_disjoint {Q : Family} (lin : Linear Q) (p : Fin 13)
    {A B : Line} (a : A ∈ Q) (b : B ∈ Q) (pa : p ∈ A) (pb : p ∈ B) (ab : A ≠ B) :
    Disjoint (A.erase p) (B.erase p) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact ab (determined lin (mem_erase.mp hx).1.symm a b pa (mem_erase.mp hx).2 pb (mem_erase.mp hy).2)

/-- Once every longer line through a pivot is fixed, its two-point lines are forced. -/
theorem forced_pair {Q : Family} (lin : Linear Q) (cover : Covers Q)
    {p x : Fin 13} (ne : p ≠ x) :
    ({p,x} : Line) ∈ Q ↔ ¬ ∃ L ∈ Q, p ∈ L ∧ x ∈ L ∧ 3 ≤ L.card := by
  have two : ({p,x} : Line).card = 2 := by simp [ne]
  constructor
  · rintro a ⟨L,hL,hp,hx,n⟩
    have eq := determined lin ne a hL (by simp) (by simp) hp hx
    rw [← eq,two] at n
    omega
  · intro hn
    obtain ⟨L,hL,hp,hx⟩ := cover p x ne
    have sub : ({p,x} : Line) ⊆ L := insert_subset hp (singleton_subset_iff.mpr hx)
    have small : L.card < 3 := Nat.lt_of_not_ge (fun h => hn ⟨L,hL,hp,hx,h⟩)
    have eq := eq_of_subset_of_card_le sub (by omega)
    exact eq.symm ▸ hL

end EFL13M33Three

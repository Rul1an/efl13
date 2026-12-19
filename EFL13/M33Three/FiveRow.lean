module
public import EFL13.M33Three.FiveUnconditional

@[expose] public section
namespace EFL13M33Three.TriFive
open EFL13Geometry EFL13Completion Finset

abbrev Counts := Nat × Nat × Nat × Nat × Nat
def profileOf (Q : Family) : Counts := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5)
def solvedRow : Counts := (52,39,13,0,0)

theorem closeRow {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (same : profileOf Q = solvedRow) : Colorable Q := by
  simp only [profileOf,solvedRow,Prod.mk.injEq] at same
  apply thirteenTriples Q lin sz _ same.2.2.1
  intro L h
  by_contra! hi
  have large := cap L h
  have pos : 0 < count Q L.card := card_pos.mpr ⟨L,mem_filter.mpr ⟨h,rfl⟩⟩
  rcases (show L.card = 4 ∨ L.card = 5 by omega) with e|e <;> rw [e] at pos <;> omega

theorem removeRow {Q : Family} {rs : List Counts} (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cap : ∀ L ∈ Q, L.card ≤ 5) (mem : profileOf Q ∈ rs) :
    Colorable Q ∨ profileOf Q ∈ rs.erase solvedRow := by
  by_cases same : profileOf Q = solvedRow
  · exact .inl (closeRow sz lin cap same)
  exact .inr ((List.mem_erase_of_ne same).mpr mem)
end EFL13M33Three.TriFive

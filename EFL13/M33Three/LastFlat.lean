module
public import EFL13.M33Three.LastFinish
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Last
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve FlatCut
variable {Q S : Family} {T A B : Line} {x y a b p q u v w z : Fin 13}
def Remainder (Q : Family) : Prop := 125 ≤ energy Q ∧ Steep Q

theorem restrict (lin : Linear Q) (t : count Q 3 = 13) (cov : Covers Q)
    (sz : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (domain : Domain Q) (no : ¬ Colorable Q) : Remainder Q := by
  obtain ⟨le,alt⟩ := Leaf.restrict lin t cov sz domain no
  refine ⟨le,?_⟩
  rcases alt with steep|⟨_,f,top,m⟩
  · exact steep
  have h : hist Q ∈ Cost127.pending := by rw [m]; simp [Cost127.pending]
  exact (no (colour ⟨lin,t,f,top,h⟩ m cov sz)).elim

theorem required (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (no : ¬ Colorable Q) : Remainder Q := by
  have sizes' (L) (hl : L ∈ Q) : L.card = 2 ∨ L.card = 3 := by
    have := sz L hl
    have := cap L hl
    omega
  exact restrict lin t cov sizes' (necessary lin sz cov cap t no) no

theorem flat_colour (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (flat : Flat Q) : Colorable Q := by
  by_contra no
  obtain ⟨T,ht,small,_⟩ := (required lin sz cov cap t no).2
  have := hits_exact lin ht
  have := flat T ht
  omega
end EFL13M33Three.Outside.Regular.Last

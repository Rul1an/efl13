module
public import EFL13.M33Three.Cost127Close
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

def pending : List Distribution :=
   [(0,1,2,6,4),(0,1,1,8,3),(0,0,4,5,4)]

def Remainder (Q : Family) : Prop :=
  125 ≤ energy Q ∧ (Steep Q ∨
    (Pivot Q ∧ Flat Q ∧ (∀ p, degree Q p ≤ 4) ∧ hist Q ∈ pending))

theorem restrict (lin : Linear Q) (t : count Q 3 = 13)
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (domain : Domain Q) (no : ¬ Colorable Q) : Remainder Q := by
  obtain ⟨le,alt⟩ := Cost129.restrict lin t sizes domain no
  refine ⟨le,?_⟩
  rcases alt with steep|⟨piv,f,top,m⟩
  · exact .inl steep
  refine .inr ⟨piv,f,top,?_⟩
  have bad : hist Q ≠ (0,0,5,3,5) := fun eq => no (colour ⟨lin,t,f,top,eq⟩ sizes)
  simp only [Cost129.pending,List.mem_cons,List.not_mem_nil,or_false] at m
  simp only [pending,List.mem_cons,List.not_mem_nil,or_false]
  rcases m with e|e|e|e
  · exact .inl e
  · exact .inr (.inl e)
  · exact (bad e).elim
  · exact .inr (.inr e)

theorem sufficient (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (solve : Remainder Q → Colorable Q) : Colorable Q := by
  by_contra no
  have sizes (L) (hl : L ∈ Q) : L.card = 2 ∨ L.card = 3 := by
    have := sz L hl
    have := cap L hl
    omega
  exact no (solve (restrict lin t sizes (necessary lin sz cov cap t no) no))
end EFL13M33Three.Outside.Regular.Cost127

module
public import EFL13.M33Three.FlatCutRadial
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}
theorem colour (d : Data Q) (f : FourLow Q) (cov : Covers Q)
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3) : Colorable Q := by
  by_cases miss : TwoMissing Q
  · obtain ⟨x,y,z,a,T,s⟩ := patterns d f cov (fun L l => by have := sizes L l; omega) miss
    rcases s.alt with pair|triple
    · exact s.branch d f cov sizes pair
    exact s.radial d f cov sizes triple
  exact surround d f cov sizes miss

def pending : List Distribution := [(0,1,2,6,4),(0,1,1,8,3)]

def Remainder (Q : Family) : Prop :=
  125 ≤ energy Q ∧ (Steep Q ∨
    (Pivot Q ∧ Flat Q ∧ (∀ p, degree Q p ≤ 4) ∧ hist Q ∈ pending))

theorem restrict (lin : Linear Q) (t : count Q 3 = 13) (cov : Covers Q)
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (domain : Domain Q) (no : ¬ Colorable Q) : Remainder Q := by
  obtain ⟨le,alt⟩ := Cost127.restrict lin t sizes domain no
  refine ⟨le,?_⟩
  rcases alt with steep|⟨piv,f,top,m⟩
  · exact .inl steep
  refine .inr ⟨piv,f,top,?_⟩
  have bad : ¬ FourLow Q := fun eq => no (colour ⟨lin,t,f,top,m⟩ eq cov sizes)
  simp only [Cost127.pending,List.mem_cons,List.not_mem_nil,or_false] at m
  simp only [pending,List.mem_cons,List.not_mem_nil,or_false]
  unfold FourLow at bad
  rcases m with e|e|e
  · exact .inl e
  · exact .inr e
  exact (bad e).elim

theorem sufficient (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (solve : Remainder Q → Colorable Q) : Colorable Q := by
  by_contra no
  have sizes (L) (hl : L ∈ Q) : L.card = 2 ∨ L.card = 3 := by
    have := sz L hl
    have := cap L hl
    omega
  exact no (solve (restrict lin t cov sizes (necessary lin sz cov cap t no) no))
end EFL13M33Three.Outside.Regular.FlatCut

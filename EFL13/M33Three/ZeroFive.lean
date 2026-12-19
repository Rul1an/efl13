module
public import EFL13.M33Three.ZeroCost
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Zero
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T F : Line} {x y h : Fin 13}

def pending : List Distribution :=
   [(0,1,3,4,5),(0,1,2,6,4),(0,1,1,8,3),(0,0,5,3,5),(0,0,4,5,4)]

def Remainder (Q : Family) : Prop :=
  125 ≤ energy Q ∧ (Steep Q ∨
    (Pivot Q ∧ Flat Q ∧ (∀ p, degree Q p ≤ 4) ∧ hist Q ∈ pending))

theorem five (lin : Linear Q) (t : count Q 3 = 13)
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (no : ¬ Colorable Q) (f : Flat Q) (top : ∀ p, degree Q p ≤ 4) (m : hist Q ∈ eight) :
    hist Q ∈ pending := by
  obtain ⟨_,_,sq⟩ := distribution top t
  have one := ones t f top
  have single := single_three t f top
  have ne : hist Q ≠ (1,0,0,9,3) := fun h => no (colour ⟨lin,t,f,top,h⟩ sizes)
  simp only [eight,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with h|h|h|h|h|h|h|h
  · contradiction
  · simp only [hist,Prod.mk.injEq] at h
    omega
  · simp [h,pending]
  · simp [h,pending]
  · simp [h,pending]
  · simp only [hist,Prod.mk.injEq] at h
    have := single h.2.2.2.1
    omega
  · simp [h,pending]
  · simp [h,pending]

theorem restrict (lin : Linear Q) (t : count Q 3 = 13)
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (domain : Domain Q) (no : ¬ Colorable Q) : Remainder Q := by
  refine ⟨domain.1,?_⟩
  rcases domain.2 with steep|⟨piv,f,top,m⟩
  · exact .inl steep
  exact .inr ⟨piv,f,top,five lin t sizes no f top m⟩

theorem reduce (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (solve : Remainder Q → Colorable Q) : Colorable Q := by
  by_contra no
  have sizes (L) (hl : L ∈ Q) : L.card = 2 ∨ L.card = 3 := by
    have := sz L hl
    have := cap L hl
    omega
  exact no (solve (restrict lin t sizes (necessary lin sz cov cap t no) no))
end EFL13M33Three.Outside.Regular.Zero

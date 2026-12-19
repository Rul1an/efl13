module
public import EFL13.M33Three.PlaneCommon
public import EFL13.M33Three.PlaneShape
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Plane
open EFL13Geometry EFL13Completion Finset
variable {Q : Family} {F A B C : Line} {x y z : ℕ}
open Single

theorem admissible (lin : Linear Q) (seven : F.card = 7)
    (inner : ∀ p ∈ F, degree (withinSet Q F) p = 3)
    (eq : crosses Q F = {A,B,C}) (T) (ht : T ∈ Q) (size : T.card = 2 ∨ T.card = 3) :
    shape T.card (F ∩ T).card (A ∩ T).card (B ∩ T).card (C ∩ T).card = true := by
  by_cases cr : T ∈ crosses Q F
  · have d := (mem_filter.mp (crossing cr).1).2
    rw [eq,mem_insert,mem_insert,mem_singleton] at cr
    rcases cr with rfl|rfl|rfl <;> simp [shape,d]
  have small (L : Line) (hl : L ∈ crosses Q F) : (L ∩ T).card ≤ 1 :=
    lin L (mem_filter.mp (crossing hl).1).1 T ht (fun e => cr (e ▸ hl))
  have a := small A (by rw [eq]; simp)
  have b := small B (by rw [eq]; simp)
  have c := small C (by rw [eq]; simp)
  rcases size with d|d
  · have h := short lin seven inner ht (fun m => by
      have := (mem_filter.mp (mem_filter.mp m).1).2
      omega)
    simp [shape,d,a,b,c,h]
  by_cases ins : T ⊆ F
  · simp [shape,d,inter_eq_right.mpr ins]
  have out : T ⊆ Fᶜ := by
    by_contra no
    exact cr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,d⟩,
      fun h => ins (mem_filter.mp h).2⟩,fun h => no (mem_filter.mp h).2⟩)
  have z := co_count F T
  rw [inter_eq_right.mpr out,d] at z
  simp [shape,d,a,b,c,show (F ∩ T).card = 0 by omega]

theorem colour (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13) (b : Balanced Q)
    (seven : F.card = 7) (plane : (withinSet Q F).card = 7) : Colorable Q := by
  obtain ⟨inner,one,h⟩ := split_plane lin t b seven plane
  rcases h with ⟨four,k,outer⟩|⟨out,num,outer⟩
  · exact two lin sz cap seven inner one four k outer
  obtain ⟨A,B,C,ab,ac,bc,eq⟩ := card_eq_three.mp num
  have ha : A ∈ crosses Q F := by rw [eq]; simp
  have hb : B ∈ crosses Q F := by rw [eq]; simp
  have hc : C ∈ crosses Q F := by rw [eq]; simp
  obtain ⟨qa,sa⟩ := mem_filter.mp (crossing ha).1
  obtain ⟨qb,sb⟩ := mem_filter.mp (crossing hb).1
  obtain ⟨qc,sc⟩ := mem_filter.mp (crossing hc).1
  have g : Frame F A B C (A ∩ B).card (A ∩ C).card (B ∩ C).card :=
    ⟨seven,sa,sb,sc,one _ ha,one _ hb,one _ hc,rfl,rfl,rfl,
      separate b inner ha hb ab,separate b inner ha hc ac,separate b inner hb hc bc,
      no_common lin b seven inner out num outer ha hb ab eq⟩
  have sizes (T) (ht : T ∈ Q) : T.card = 2 ∨ T.card = 3 := by
    have := sz T ht
    have := cap T ht
    omega
  exact by_frame lin g (lin A qa B qb ab) (lin A qa C qc ac) (lin B qb C qc bc) sizes
    (fun T ht => admissible lin seven inner eq T ht (sizes T ht))

def Remaining (Q : Family) : Prop :=
  Balanced Q ∧ ¬ Six (tri Q) ∧ (¬ ∃ F : Line, F.card = 7 ∧ (withinSet Q F).card = 7) ∧
  ∃ S ⊆ tri Q, Critical S ∧ 9 ≤ S.card ∧ S.card ≤ 13 ∧ high S = high Q

theorem reduce (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (solve : Pivot Q → (125 ≤ energy Q ∨ Remaining Q) → Colorable Q) : Colorable Q := by
  apply TripleLow.reduce lin sz cov cap t
  intro piv why
  rcases why with big|⟨b,no,alt⟩
  · exact solve piv (.inl big)
  by_cases has : ∃ F : Line, F.card = 7 ∧ (withinSet Q F).card = 7
  · obtain ⟨F,seven,plane⟩ := has
    exact colour lin sz cap t b seven plane
  exact solve piv (.inr ⟨b,no,has,alt.resolve_left has⟩)
end EFL13M33Three.Outside.Regular.Plane

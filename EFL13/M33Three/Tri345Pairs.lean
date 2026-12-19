module
public import EFL13.M33Three.Tri345Start
@[expose] public section
namespace EFL13M33Three.Tri345
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open FourRepair Outside
variable {Q : Family} {T : Line} {a b c x y z : Fin 13}

theorem fresh {A D : Line} (less : D.card < A.card) : ∃ i ∈ A, i ∉ D :=
  not_subset.mp (fun h => (Nat.not_le_of_lt less) (card_le_card h))

theorem choose_pair (A : Fin 13 → Line) (mate : Fin 13 → Fin 13 → Fin 13)
    (g : Line → Fin 13) (spec : ∀ x i, mate x i ≠ x → g {x,mate x i} = i)
    (xz : x ≠ z) (sz : 2 ≤ (A z).card) (sx : 3 ≤ (A x).card)
    (tight : (A x).card = 3 → ∀ i ∈ A x, mate x i ≠ z) :
    ∃ i ∈ A x, ∃ j ∈ A z, i ≠ j ∧ Disjoint ({x,mate x i} : Line) ({z,mate z j} : Line) := by
  obtain ⟨j,hj,out⟩ := fresh (A := A z) (D := {g {z,x}}) (by simp;omega)
  have nx : mate z j ≠ x := by
    intro e
    have h := spec z j (by rw [e];exact xz)
    rw [e] at h
    exact out (mem_singleton.mpr h.symm)
  let D : Line := {j,g {x,mate z j}}
  have le : D.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  obtain ⟨i,hi,no,nz⟩ : ∃ i ∈ A x, i ∉ D ∧ mate x i ≠ z := by
    by_cases small : (A x).card = 3
    · obtain ⟨i,hi,no⟩ := fresh (show D.card < (A x).card by omega)
      exact ⟨i,hi,no,tight small i hi⟩
    have := card_insert_le (g {x,z}) D
    obtain ⟨i,hi,no⟩ := fresh (show (insert (g {x,z}) D).card < (A x).card by omega)
    refine ⟨i,hi,fun h => no (mem_insert_of_mem h),?_⟩
    intro e
    have h := spec x i (by rw [e];exact xz.symm)
    rw [e] at h
    exact no (mem_insert.mpr (Or.inl h.symm))
  have distinct : mate x i ≠ mate z j := by
    intro e
    have h := spec x i (by rw [e];exact nx)
    rw [e] at h
    exact no (mem_insert_of_mem (mem_singleton.mpr h.symm))
  refine ⟨i,hi,j,hj,fun e => no (mem_insert.mpr (Or.inl e)),?_⟩
  simp [xz.symm,nx,nz.symm,distinct.symm]

noncomputable def partner (Q : Family) (T : Line) (g : Line → Fin 13) (x i : Fin 13) : Fin 13 := by
  classical
  exact if h : ∃ y, ({x,y} : Line) ∈ core Q T ∧ g {x,y} = i then h.choose else x

theorem partner_spec (Q : Family) (T : Line) (g : Line → Fin 13) (x i : Fin 13)
    (ne : partner Q T g x i ≠ x) : g {x,partner Q T g x i} = i := by
  unfold partner at *
  split <;> rename_i h
  · exact h.choose_spec.2
  rw [dite_eq_right h] at ne
  exact (ne rfl).elim

theorem donor {g : Line → Fin 13} (ok : Proper (core Q T) g)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {k i : Fin 13} (hi : i ∈ avail Q T c g k x)
    {L : Line} (l : L ∈ core Q T) (xl : x ∈ L) (e : g L = i) :
    L = {x,partner Q T g x i} := by
  obtain ⟨m,_⟩ := mem_filter.mp l
  obtain ⟨_,lq⟩ := mem_erase.mp m
  have two : L.card = 2 := by
    have := sz _ lq
    have := cap _ lq
    have h : L.card ≠ 3 := by
      intro eq
      exact (mem_sdiff.mp hi).2 (mem_union_right _ (mem_image.mpr
        ⟨L,mem_filter.mpr ⟨mem_filter.mpr ⟨lq,eq⟩,xl⟩,e⟩))
    omega
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (L.erase x).card = 1 by rw [card_erase_of_mem xl,two])
  have id : ({x,y} : Line) = L := by rw [← hy,insert_erase xl]
  have h : ∃ y, ({x,y} : Line) ∈ core Q T ∧ g {x,y} = i := ⟨y,by rw [id];exact ⟨l,e⟩⟩
  rw [partner,dite_eq_left h]
  by_contra diff
  exact ok _ l _ h.choose_spec.1 diff ⟨x,mem_inter.mpr ⟨xl,by simp⟩⟩ (e.trans h.choose_spec.2.symm)
end EFL13M33Three.Tri345

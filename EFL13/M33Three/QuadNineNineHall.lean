module
public import EFL13.M33Three.QuadNineFieldClique
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.Sigma
@[expose] public section

namespace EFL13M33Three.QuadNine.NineRows
open Finset LL
open EFL13Geometry (Family)

def Requests (R : Fin 4 → Family) (i : Fin 4) := 6 - 2 * (R i).card

def Enough (R : Fin 4 → Family) (A : Fin 4 → Line) :=
  ∀ U : Finset (Fin 4), (∑ i ∈ U, Requests R i) ≤ (U.biUnion A).card

/-- Assign distinct points to the requests, then give every remaining available
point to one eligible row, preserving the initial assignment. -/
theorem allocate (R : Fin 4 → Family) (A : Fin 4 → Line) (h : Enough R A)
    (V : Line) (avail : V ⊆ univ.biUnion A) :
    ∃ D : Fin 4 → Line, (∀ i, D i ⊆ A i) ∧ (∀ i, Requests R i ≤ (D i).card) ∧
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧ V ⊆ univ.biUnion D := by
  classical
  let T := Σ i : Fin 4, Fin (Requests R i)
  let opts : T → Line := fun t => A t.1
  have hall (S : Finset T) : S.card ≤ (S.biUnion opts).card := by
    let U := S.image Sigma.fst
    have sub : S ⊆ U.sigma (fun i => (univ : Finset (Fin (Requests R i)))) := by
      intro t ht
      exact mem_sigma.mpr ⟨mem_image_of_mem _ ht, mem_univ _⟩
    have inc : U.biUnion A ⊆ S.biUnion opts := by
      intro x hx
      obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
      exact mem_biUnion.mpr ⟨t,ht,xi⟩
    apply le_trans _ ((h U).trans (card_le_card inc))
    have bound := card_le_card sub
    rw [Finset.card_sigma] at bound
    simpa only [card_univ, Fintype.card_fin] using bound
  obtain ⟨f,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' opts).mp hall
  have assign (x : Point) (hx : x ∈ univ.biUnion A) :
      ∃ i, x ∈ A i ∧ ∀ t, f t = x → t.1 = i := by
    by_cases used : ∃ t, f t = x
    · obtain ⟨t,rfl⟩ := used
      exact ⟨t.1,ok t,fun s e => congrArg Sigma.fst (inj e)⟩
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp hx
    exact ⟨i,xi,fun t e => (used ⟨t,e⟩).elim⟩
  choose! owner eligible keep using assign
  let D := fun i => (A i).filter (fun x => owner x = i)
  refine ⟨D,fun i => filter_subset _ _,?_,?_,?_⟩
  · intro i
    let g : Fin (Requests R i) → Point := fun j => f ⟨i,j⟩
    have mem (j : Fin (Requests R i)) : g j ∈ D i := by
      have xi : g j ∈ A i := ok ⟨i,j⟩
      have hx : g j ∈ univ.biUnion A := mem_biUnion.mpr ⟨i,mem_univ _,xi⟩
      exact mem_filter.mpr ⟨xi,(keep _ hx ⟨i,j⟩ rfl).symm⟩
    have mono : Function.Injective g := by
      intro j k e
      exact eq_of_heq (Sigma.mk.inj (inj e)).2
    have inc : univ.image g ⊆ D i := image_subset_iff.mpr (fun j _ => mem j)
    simpa only [card_image_of_injective _ mono, card_univ, Fintype.card_fin] using card_le_card inc
  · intro i j ne
    exact disjoint_left.mpr fun _ a b => ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  · intro x hx
    exact mem_biUnion.mpr ⟨owner x,mem_univ _,mem_filter.mpr ⟨eligible x (avail hx),rfl⟩⟩

end EFL13M33Three.QuadNine.NineRows

module
public import EFL13.M33Three.FifteenPhysicalFrame
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Finset

def slot (i : Fin 5) (j : Fin 2) : Fin 10 := finProdFinEquiv (i,j)

theorem fifteen_coordinates {Q : Family} (lin : Linear Q) (t : count Q 3 = 15)
    (absent : ¬ Linked Q 3) {p : Fin 13} (hp : p ∈ highPoints Q 3) :
    ∃ c : Fin 10 ≃ ↥((highPoints Q 3)ᶜ),
    ∃ E : Fin 5 ≃ ↥(fan Q p), ∀ i,
      (E i).val \ highPoints Q 3 = {(c (slot i 0)).val,(c (slot i 1)).val} := by
  classical
  let H := highPoints Q 3
  obtain ⟨n,span,dis,full⟩ := fifteen_fan lin t absent hp
  let E := (equivFinOfCardEq n).symm
  let endAt (i : Fin 5) := (equivFinOfCardEq (span _ (E i).property).1).symm
  let atSlot (a : Fin 5 × Fin 2) : ↥(Hᶜ) :=
    ⟨(endAt a.1 a.2).val,(span _ (E a.1).property).2 (endAt a.1 a.2).property⟩
  have inj : Function.Injective atSlot := by
    rintro ⟨i,j⟩ ⟨k,l⟩ eq
    have e : (endAt i j).val = (endAt k l).val := congrArg Subtype.val eq
    have ik : i=k := by
      by_contra v
      have diff : (E i).val ≠ (E k).val := fun w => v (E.injective (Subtype.ext w))
      exact disjoint_left.mp (dis _ (E i).property _ (E k).property diff) (endAt i j).property
        (e ▸ (endAt k l).property)
    subst k
    have jl : j=l := (endAt i).injective (Subtype.ext e)
    subst l
    rfl
  have onto : Function.Surjective atSlot := by
    intro x
    have hx := x.property
    change x.val ∈ (highPoints Q 3)ᶜ at hx
    have xb : x.val ∈ (fan Q p).biUnion (fun L => L.erase p) :=
      (congrArg (fun S : Line => x.val ∈ S) full).mpr hx
    obtain ⟨L,hL,xl⟩ := mem_biUnion.mp xb
    obtain ⟨i,ei⟩ := E.surjective ⟨L,hL⟩
    have vv : (E i).val=L := congrArg Subtype.val ei
    obtain ⟨j,ej⟩ := (endAt i).surjective ⟨x.val,vv.symm ▸ xl⟩
    have valj : (endAt i j).val=x.val := congrArg Subtype.val ej
    exact ⟨(i,j),Subtype.ext valj⟩
  let c : Fin 10 ≃ ↥(Hᶜ) := finProdFinEquiv.symm.trans (Equiv.ofBijective atSlot ⟨inj,onto⟩)
  have at_eq (i j) : (c (slot i j)).val = (endAt i j).val := by
    change (atSlot (finProdFinEquiv.symm (finProdFinEquiv (i,j)))).val = _
    rw [Equiv.symm_apply_apply]
  refine ⟨c,E,fun i => ?_⟩
  rw [at_eq,at_eq]
  have same : (E i).val \ H = (E i).val.erase p := by
    ext x
    constructor
    · intro h
      obtain ⟨xl,nh⟩ := mem_sdiff.mp h
      exact mem_erase.mpr ⟨fun eq => nh (eq ▸ hp),xl⟩
    · intro h
      exact mem_sdiff.mpr ⟨(mem_erase.mp h).2,mem_compl.mp ((span _ (E i).property).2 h)⟩
  change (E i).val \ H = _
  rw [same]
  ext x
  constructor
  · intro hx
    obtain ⟨j,eq⟩ := (endAt i).surjective ⟨x,hx⟩
    have vals : (endAt i j).val = x := congrArg Subtype.val eq
    have zero_or_one : j=0 ∨ j=1 := (by decide : ∀ j : Fin 2, j=0 ∨ j=1) j
    rcases zero_or_one with rfl|rfl <;> simp [← vals]
  · intro hx
    rcases mem_insert.mp hx with e|e
    · exact e ▸ (endAt i 0).property
    · exact (mem_singleton.mp e) ▸ (endAt i 1).property
end EFL13M33Three.Outside

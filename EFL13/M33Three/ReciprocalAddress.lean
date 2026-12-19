module
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
public import EFL13.M33Three.ReciprocalCodes
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Seven
open EFL13Geometry EFL13Completion EFLMask Finset
variable {Q : Family}
set_option maxHeartbeats 6400000

abbrev Slot := Option (I × Bool)
def address : Slot → Fin 13
  | none => 0
  | some (i,false) => ⟨1+i.val,by omega⟩
  | some (i,true) => ⟨7+i.val,by omega⟩
def point (r : Arms Q) : Slot → Fin 13
  | none => r.p
  | some (i,false) => r.h i
  | some (i,true) => r.l i

theorem point_inj (r : Arms Q) : Function.Injective (point r) := by
  have lp (i) : r.l i ≠ r.p := fun e => r.lower i (e.symm ▸ r.high)
  have lh (i j) : r.l i ≠ r.h j := fun e => r.lower i (e.symm ▸ r.upper j)
  rintro (_|⟨i,_|_⟩) (_|⟨j,_|_⟩) <;>
    simp [point,r.hp,lp,lh,fun i => (r.hp i).symm,fun i => (lp i).symm,
      fun i j => (lh i j).symm,r.injH.eq_iff,r.injL.eq_iff]

def Raw (Q : Family) (σ : Fin 13 ↪ Fin 13) :=
  (tri Q).image (fun T => mask (T.map σ))

theorem addressed (r : Arms Q) :
    ∃ σ : Fin 13 ↪ Fin 13,
      (∀ i, wing i + (1 + 2^(1+i.val)) ∈ Raw Q σ) ∧
      ∀ i a b, a ≠ b → Hold r i a b → wing i + edge a b ∈ Raw Q σ := by
  have key : ∀ i j : Slot, address i = address j → i = j := by decide +kernel
  let e := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨point_inj r,by decide⟩)
  let σ : Fin 13 ↪ Fin 13 := e.symm.toEmbedding.trans ⟨address,fun _ _ h => key _ _ h⟩
  have apply (s : Slot) : σ (point r s) = address s := by
    change address (e.symm (e s)) = _
    rw [e.symm_apply_apply]
  have p : σ r.p = 0 := apply none
  have h (i) : σ (r.h i) = ⟨1+i.val,by omega⟩ := apply (some (i,false))
  have l (i) : σ (r.l i) = ⟨7+i.val,by omega⟩ := apply (some (i,true))
  refine ⟨σ,?_,?_⟩
  · intro i
    refine mem_image.mpr ⟨_,r.arm i,?_⟩
    have ne : r.p ≠ r.l i := fun e => r.lower i (e ▸ r.high)
    have hl : r.h i ≠ r.l i := fun e => r.lower i (e ▸ r.upper i)
    simp [mask,ne,hl,(r.hp i).symm]
    simp [p,h,l,wing]; omega
  · intro i a b ab hold
    refine mem_image.mpr ⟨_,hold,?_⟩
    have ne (j) : r.l i ≠ r.h j := fun e => r.lower i (e.symm ▸ r.upper j)
    simp [mask,ne,r.injH.eq_iff,ab]
    rw [l,h,h]
    rfl
end EFL13M33Three.Outside.SmallBook.Seven

module
public import EFL13.M33Three.ReciprocalTwoBatchLongPairMove
public import EFL13.M33Three.ReciprocalTwoBatchLongLayer5
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint
open Finset LL NineRows OrbitRows Walk8
open EFL13Geometry (Family Linear)
open EFLOuter (mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option autoImplicit false


def PairLayer (layer : Layer) : Prop :=
  ∀ t ∈ layer, ∀ T, Stripe3.Listed T t → (∀ M ∈ T, M.card = 3) →
    Linear T ∧ PairBank T

theorem pairLayerFive (banks : ∀ t ∈ lev5, PairBank (base t)) : PairLayer lev5 := by
  intro t ht T ls _
  have ok := List.all_eq_true.mp clearFive _ ht
  have ref := OddFour.Cells.Pilot4.listedFast (List.all_eq_true.mp listedFive _ ht)
  have eq : T = base t := image_injective mask_injective
    ((show T.image mask = t.toFinset from ls).trans
      (show (base t).image mask = t.toFinset from ref.1).symm)
  refine ⟨clear_sound ls ok,?_⟩
  rw [eq]
  exact banks t ht


theorem pairTables {layer : Layer} (h : PairLayer layer) : LongTables layer := by
  intro t ht T ls tr
  obtain ⟨lin,bank⟩ := h t ht T ls tr
  exact ⟨lin,pairTable bank⟩

theorem pairThird (h : PairLayer lev5) : ThirdFull := by
  intro t ht T ls tr R valid sz
  have z : R 3 = ∅ := card_eq_zero.mp (by simpa using sz 3)
  exact (h t ht T ls tr).2 (R 0)
    ⟨valid.rows _,valid.sub _,Or.inl (by simpa using sz 0)⟩ (R 1)
    ⟨valid.rows _,valid.sub _,Or.inl (by simpa using sz 1)⟩ R rfl rfl
    (Or.inr ⟨⟨valid.rows _,valid.sub _,by simpa using sz 2⟩,z⟩)

theorem bothFive (h : ∀ t ∈ lev5, PairBank (base t)) :
    LongTables lev5 ∧ ThirdFull :=
  ⟨pairTables (pairLayerFive h),pairThird (pairLayerFive h)⟩

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint

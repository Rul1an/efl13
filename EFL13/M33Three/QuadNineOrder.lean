module
public import EFL13.M33Three.QuadNineRows
public import Mathlib.Data.Fin.Tuple.Sort
@[expose] public section

namespace EFL13M33Three.QuadNine
open Finset LL
set_option maxHeartbeats 2400000
variable {F : Finset Line} {L : Line}
structure Order4 (F : Finset Line) (L : Line) where
  anchor : Fin 4 ≃ ↥L
  sorted : Antitone (fun i => r F L (anchor i).val)

theorem Quad.order (S : Quad F L) : Nonempty (Order4 F L) := by
  let e : Fin 4 ≃ ↥L := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,S.four])).symm
  let f (i : Fin 4) := OrderDual.toDual (r F L (e i).val)
  exact ⟨⟨(Tuple.sort f).trans e,fun _ _ h => Tuple.monotone_sort f h⟩⟩

namespace Order4
variable (T : Order4 F L)
def index (a : Point) : Fin 4 := if ha : a ∈ L then T.anchor.symm ⟨a,ha⟩ else 0
def R (i : Fin 4) := pairsAt F L (T.anchor i).val
theorem back (a : Point) (ha : a ∈ L) : (T.anchor (T.index a)).val = a := by
  simp [index,ha]
theorem unique : Set.InjOn T.index (↑L : Set Point) := by
  intro a ha b hb eq
  exact (T.back a ha).symm.trans ((congrArg (fun i => (T.anchor i).val) eq).trans (T.back b hb))
theorem edge (S : Quad F L) (i : Fin 4) : Row (outside L) (T.R i) :=
  S.matching (T.anchor i).property
theorem apart (S : Quad F L) {i j : Fin 4} (h : i ≠ j) : Disjoint (T.R i) (T.R j) :=
  S.different (T.anchor i).property (T.anchor j).property
    (fun e => h (T.anchor.injective (Subtype.ext e)))
theorem size (S : Quad F L) (i : Fin 4) : (T.R i).card = r F L (T.anchor i).val :=
  S.pairCount _
end Order4
end EFL13M33Three.QuadNine

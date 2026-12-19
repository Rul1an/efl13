module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeCells
public import EFL13.M33Three.ReciprocalTwoBatchCellTree
public import EFL13.M33Three.ReciprocalTwoBatchSevenShapes
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree
open Finset LL Mono39 Walk8
open EFL13Geometry (Family)
set_option maxHeartbeats 3200000

def Assignment (pool : Board) (g : Line → Shade) (S : Family) (Z : Finset (Fin 4))
    (W : Board) : Prop :=
  ∃ V : Request → Board,
    (∀ a, active S Z a → Good pool g (row a) (V a) ∧ V a ⊆ W) ∧
    ∀ a b, active S Z a → active S Z b → ∀ x ∈ V a, x ∈ V b → a = b

structure Branches (T : Family) (g : Line → Shade) (u : Shade) (pool : Board) : Prop where
  free : ∀ z ∈ pool, z.1 ∈ firstNine ∧ z.2 ≠ u ∧
    ∀ e ∈ net firstNine T, z.1 ∈ e → g e ≠ z.2
  size : 4 ≤ pool.card
  many : 3 ≤ (singles T g u).card
  doubles : ∀ A, Row firstNine A → A ⊆ net firstNine T → Fits g u A →
    A.card = 2 → 4 ≤ (options pool g A).card
  check : ∀ d q z, Peak d q z →
    ∀ S ⊆ singles T g u, S.card = q → ∀ Z : Finset (Fin 4), Z.card = z →
    CellTree.Tree (Assignment pool g S Z) d ∅

theorem Branches.robust {T : Family} {g : Line → Shade} {u : Shade} {pool : Board}
    (b : Branches T g u pool) : Robust T g u pool := by
  refine ⟨b.free,b.size,b.many,b.doubles,?_⟩
  intro d q z p U _ m S s n Z k
  obtain ⟨W,⟨V,h,j⟩,disj⟩ := CellTree.quota _ (b.check d q z p S s n Z k) U m.le
  refine ⟨V,?_,j⟩
  intro a ha
  obtain ⟨good,sub⟩ := h a ha
  refine ⟨?_,good.points,good.shades,good.quota⟩
  intro x hx
  obtain ⟨mem,free⟩ := mem_filter.mp (good.sub hx)
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem,disjoint_left.mp disj (sub hx)⟩,free⟩

def ready : Extra7 := fun T g u => ∃ pool, Branches T g u pool

theorem cells : Supply7 c3 ready 5 := by
  intro _ _ T _ _ R valid lo _ c u works cert fits
  obtain ⟨pool,b⟩ := cert
  exact plan valid lo works fits b.robust

theorem lowThree (pal : SevenPalette c3 ready) {t : ℕ} (lo : 8 ≤ t) (hi : t ≤ 10) :
    DirectBank (t-3) c3 := directThree pal cells (by omega) (by omega)

end EFL13M33Three.QuadNine.OddThree

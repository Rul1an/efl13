module
public import EFL13.M33Three.ReciprocalTwoBatchOrFour
@[expose] public section

/-!
# Selector-Axis Splitting for 322 (`part322`, `twoParts322`, `threeParts322`) — NEON-KORT322

Splits the long selector list `rowMasks roots 3` in `OrFour.divided` into two (`U ++ V`) or
three (`U ++ (V ++ W)`) consecutive slices so each slice can be checked in a smaller memory
envelope and combined directly into `Entry322 roots`.
-/

namespace EFL13M33Three.QuadNine.Walk10.Few.OrFour
open EFL13Geometry Finset Outside Batch

/-- Divided 322 check restricted to a selector slice `X` of the long axis `rowMasks roots 3`. -/
def part322 (D : Stripe3.Board) (roots : Rep) (cut : ℕ → ℕ) (X : List Rep) :=
  productCheck D.w (selectedSide D roots cut false) (selectedSide D roots cut true)
    (reserved D) (rowMasks roots 2) X

private theorem productCheck_append (w : ℕ) (left right short : Rep → ℕ) (R U V : List Rep)
    (hu : productCheck w left right short R U = true)
    (hv : productCheck w left right short R V = true) :
    productCheck w left right short R (U ++ V) = true := by
  unfold productCheck at hu hv ⊢
  obtain ⟨hsz, hU⟩ := Bool.and_eq_true_iff.mp hu
  obtain ⟨_, hV⟩ := Bool.and_eq_true_iff.mp hv
  exact Bool.and_eq_true_iff.mpr ⟨hsz, by rw [List.all_append, hU, hV]; rfl⟩

/-- Combine two consecutive selector slices `U ++ V = rowMasks roots 3` into `Entry322 roots`. -/
theorem twoParts322 {D : Stripe3.Board} {roots : Rep} {cut : ℕ → ℕ} {U V : List Rep}
    (live : check roots D = true)
    (splitRows : rowMasks roots 3 = U ++ V)
    (left : part322 D roots cut U = true)
    (right : part322 D roots cut V = true) : Entry322 roots := by
  apply entry322 (cut := cut) live
  unfold divided
  rw [splitRows]
  exact productCheck_append _ _ _ _ _ _ _ left right

/-- Combine three consecutive selector slices `U ++ (V ++ W) = rowMasks roots 3` into
`Entry322 roots`. -/
theorem threeParts322 {D : Stripe3.Board} {roots : Rep} {cut : ℕ → ℕ} {U V W : List Rep}
    (live : check roots D = true)
    (splitRows : rowMasks roots 3 = U ++ (V ++ W))
    (first : part322 D roots cut U = true)
    (second : part322 D roots cut V = true)
    (third : part322 D roots cut W = true) : Entry322 roots :=
  twoParts322 live splitRows first (productCheck_append _ _ _ _ _ _ _ second third)

end EFL13M33Three.QuadNine.Walk10.Few.OrFour

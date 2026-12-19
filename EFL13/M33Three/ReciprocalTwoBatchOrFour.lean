module
public import EFL13.M33Three.ReciprocalTwoBatchMersenne
public import EFL13.M33Three.ReciprocalTwoBatchCombine4
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few.OrFour
open EFL13Geometry Finset Outside Batch
set_option maxHeartbeats 4200000
def productCheck (w : ℕ) (left right short : Rep → ℕ) (R X : List Rep) :=
  let B : List Card10 := R.map (fun v => (left v,right v))
  let other := pack (B.length+1) Prod.fst B
  let lanes := pack (B.length+1) Prod.snd B
  let planes := (List.range w).map (fun k => (k,Mersenne.crossed B ((other >>> k) &&& oneGrid B) ((lanes >>> k) &&& oneGrid B)))
  let target := pack (B.length+1) (fun _ => 2^B.length - 1) B
  decide (w ≤ B.length) && X.all (fun r => combine4 (short r) planes == target)


theorem same (w : ℕ) (left right short : Rep → ℕ) (R X : List Rep) :
    productCheck w left right short R X = Mersenne.productCheck w left right short R X := by
  have eq : combine4 = combine333 := funext (fun b => funext (combine4_eq b))
  unfold productCheck Mersenne.productCheck
  rw [eq]

def oneShort (D : Stripe3.Board) (roots : Rep) :=
  productCheck D.w (possible D) (possible D) (chosen D roots) (rowMasks roots 3) (rowMasks roots 2)

theorem entry332 {D : Stripe3.Board} {roots : Rep}
    (ok : check roots D = true) (test : oneShort D roots = true) : Entry332 roots := by
  unfold oneShort at test
  rw [same] at test
  exact Mersenne.entry332 ok test

def divided (D : Stripe3.Board) (roots : Rep) (cut : ℕ → ℕ) :=
  productCheck D.w (selectedSide D roots cut false) (selectedSide D roots cut true)
    (reserved D) (rowMasks roots 2) (rowMasks roots 3)

theorem entry322 {D : Stripe3.Board} {roots : Rep} {cut : ℕ → ℕ}
    (ok : check roots D = true) (test : divided D roots cut = true) : Entry322 roots := by
  unfold divided at test
  rw [same] at test
  exact Mersenne.entry322 (cut:=cut) ok test
end EFL13M33Three.QuadNine.Walk10.Few.OrFour

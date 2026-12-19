module
public import EFL13.M33Three.ProfileBatchGraph
public import EFL13.M33Three.TenClosed58
public import EFL13.M33Three.QuadBatchProgress57d9164416cf
public import EFL13.M33Three.ProfileEnergyTransfer
public import EFL13.M33Three.RidgeTwo
@[expose] public section
namespace Erdos19.Profile44Two
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Three.Outside EFL13M33Three.TenLinkedGrowth Finset
open EFLTwoQuadTypes.Batch.QuadBatchProgress57d9164416cf
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
example : CutBatch.base = [(33, 14, 18, 0, 1), (33, 15, 15, 3, 0), (35, 15, 19, 1, 0), (35, 17, 17, 0, 1), (35, 18, 14, 3, 0), (37, 18, 18, 1, 0), (37, 20, 16, 0, 1), (37, 21, 13, 3, 0), (38, 18, 20, 0, 0), (39, 21, 17, 1, 0), (39, 23, 15, 0, 1), (39, 24, 12, 3, 0), (40, 21, 19, 0, 0), (41, 24, 16, 1, 0), (41, 26, 14, 0, 1), (41, 27, 11, 3, 0), (42, 24, 18, 0, 0), (43, 27, 15, 1, 0), (43, 29, 13, 0, 1), (43, 30, 10, 3, 0), (44, 27, 17, 0, 0), (45, 30, 14, 1, 0), (45, 32, 12, 0, 1), (45, 33, 9, 3, 0), (46, 30, 16, 0, 0), (47, 33, 13, 1, 0), (47, 35, 11, 0, 1), (47, 36, 8, 3, 0), (48, 33, 15, 0, 0), (49, 36, 12, 1, 0), (49, 38, 10, 0, 1), (49, 39, 7, 3, 0), (50, 36, 14, 0, 0), (51, 39, 11, 1, 0), (51, 41, 9, 0, 1), (51, 42, 6, 3, 0), (52, 39, 13, 0, 0), (53, 42, 10, 1, 0), (53, 44, 8, 0, 1), (53, 45, 5, 3, 0), (54, 42, 12, 0, 0), (55, 45, 9, 1, 0), (56, 45, 11, 0, 0), (57, 48, 8, 1, 0)] ∧
    CutBatch.base.length = 44 ∧ CutBatch.base.Nodup := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
theorem graph
    (remaining : TwoCut.Cases CutBatch.base additionalShortCase closedExtra
      smallPairProjection oneUnusedPairProjection nonRest5 (TwoCut.pure13 PureRestrictions Tri344.Rest)) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber=13 := by
  apply CutBatch.graph56 TenClosed58.books fill44 fill48 fill50 fill52 fill54 fill56
  intro Q sz lin cov cap mem a b c d e f
  by_cases col : Colorable Q
  · exact col
  apply remaining Q sz lin cov cap mem a b c d e
  exact ⟨f,fun small t => Tri344.cut lin t sz small cov (Regular.Last.required lin sz cov small t col) col⟩
end Erdos19.Profile44Two

module
public import EFL13.M33Three.ProfileTwoGraph
public import EFL13.M33Three.ProfileBatchRows
public import EFL13.M33Three.QuadBatchRows
public import EFL13.M33Three.QuadBatchPrior
@[expose] public section
namespace Erdos19.CutBatch
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Three.Outside EFL13M33Three.TenLinkedGrowth Finset
open EFLTwoQuadTypes.Batch
theorem graph44 (books : TenQuartetTransfer32cc547ef7.Books) (s44 : Set44)
    (remaining : TwoCut.Cases (todo 44) additionalShortCase closedExtra smallPairProjection oneUnusedPairProjection nonRest5 PureRestrictions) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber=13 := by
  refine graph_after_two_cut books (n:=44) (cover44 prior s44) ?_
  apply convert_cases at44.1
  exact remaining
theorem graph48 (books : TenQuartetTransfer32cc547ef7.Books) (s44 : Set44) (s48 : Set48)
    (remaining : TwoCut.Cases (todo 48) additionalShortCase closedExtra smallPairProjection oneUnusedPairProjection nonRest5 PureRestrictions) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber=13 := by
  refine graph_after_two_cut books (n:=48) (cover48 prior s44 s48) ?_
  apply convert_cases at48.1
  exact remaining
theorem graph50 (books : TenQuartetTransfer32cc547ef7.Books) (s44 : Set44) (s48 : Set48) (s50 : Set50)
    (remaining : TwoCut.Cases (todo 50) additionalShortCase closedExtra smallPairProjection oneUnusedPairProjection nonRest5 PureRestrictions) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber=13 := by
  refine graph_after_two_cut books (n:=50) (cover50 prior s44 s48 s50) ?_
  apply convert_cases at50.1
  exact remaining
theorem graph52 (books : TenQuartetTransfer32cc547ef7.Books) (s44 : Set44) (s48 : Set48) (s50 : Set50) (s52 : Set52)
    (remaining : TwoCut.Cases (todo 52) additionalShortCase closedExtra smallPairProjection oneUnusedPairProjection nonRest5 PureRestrictions) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber=13 := by
  refine graph_after_two_cut books (n:=52) (cover52 prior s44 s48 s50 s52) ?_
  apply convert_cases at52.1
  exact remaining
theorem graph54 (books : TenQuartetTransfer32cc547ef7.Books) (s44 : Set44) (s48 : Set48) (s50 : Set50) (s52 : Set52) (s54 : Set54)
    (remaining : TwoCut.Cases (todo 54) additionalShortCase closedExtra smallPairProjection oneUnusedPairProjection nonRest5 PureRestrictions) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber=13 := by
  refine graph_after_two_cut books (n:=54) (cover54 prior s44 s48 s50 s52 s54) ?_
  apply convert_cases at54.1
  exact remaining
theorem graph56 (books : TenQuartetTransfer32cc547ef7.Books) (s44 : Set44) (s48 : Set48) (s50 : Set50) (s52 : Set52) (s54 : Set54) (s56 : Set56)
    (remaining : TwoCut.Cases base additionalShortCase closedExtra smallPairProjection oneUnusedPairProjection nonRest5 PureRestrictions) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber=13 := by
  refine graph_after_two_cut books (n:=56) (cover56 prior s44 s48 s50 s52 s54 s56) ?_
  apply convert_cases at56.1
  rw [base_ok.2.2]
  exact remaining
end Erdos19.CutBatch

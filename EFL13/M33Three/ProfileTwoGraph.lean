module
public import EFL13.M33Three.ProfileTwoAdvance
public import EFL13.M33Three.Profile55Quartets32cc547ef7
@[expose] public section

namespace Erdos19
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Three.Outside EFL13M33Three.TenLinkedGrowth Finset

/-- The quartet books and the two-quad colourings can be supplied independently. -/
theorem graph_after_two_cut (books : TenQuartetTransfer32cc547ef7.Books) {n : Nat}
    (sol : TwoCut.through n)
    (remaining : TwoCut.Cases (TwoCut.rest n TwoCut.other) additionalShortCase closedExtra
      smallPairProjection oneUnusedPairProjection nonRest5 PureRestrictions) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber=13 :=
  TwoCut.advance (A:=additionalShortCase) (B:=closedExtra) (C:=smallPairProjection)
    (D:=oneUnusedPairProjection) (E:=nonRest5) (F:=PureRestrictions)
    (Profile55Quartets32cc547ef7.graph books) sol remaining

end Erdos19

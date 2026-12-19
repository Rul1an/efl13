module
public import EFL13.M33Three.ColourFamily
public import EFL13.M33Three.Root22.Color122
@[expose] public section
namespace EFLM33Root22
open EFL13Geometry EFLMask EFLTwoFivesTwoQuads
def fixed : List Nat := [30, 480, 7680, 4354, 3, 34, 66, 130, 514, 1026, 2050]
set_option maxHeartbeats 0 in
theorem physical (Q : Family) (lin : Linear Q) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (required : ∀ a ∈ fixed, encoded Q a)
    (long : ∀ L ∈ Q, 4 ≤ L.card → EFLMask.mask L ∈ fixed) : EFL13Completion.Colorable Q :=
  EFL13M33Three.of_root_domain Q lin size fixed active122 required long
    (by decide +kernel) rootColor122
end EFLM33Root22

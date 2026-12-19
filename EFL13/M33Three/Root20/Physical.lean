module
public import EFL13.M33Three.ColourFamily
public import EFL13.M33Three.Root20.Color120
@[expose] public section
namespace EFLM33Root20
open EFL13Geometry EFLMask EFLTwoFivesTwoQuads
def fixed : List Nat := [30, 480, 7680, 259, 34, 66, 130, 514, 1026, 2050, 4098]
set_option maxHeartbeats 0 in
theorem physical (Q : Family) (lin : Linear Q) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (required : ∀ a ∈ fixed, encoded Q a)
    (long : ∀ L ∈ Q, 4 ≤ L.card → EFLMask.mask L ∈ fixed) : EFL13Completion.Colorable Q :=
  EFL13M33Three.of_root_domain Q lin size fixed active120 required long
    (by decide +kernel) rootColor120
end EFLM33Root20

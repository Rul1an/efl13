module
public import EFL13.M33Three.ColourFamily
public import EFL13.M33Three.Root29.Color129
@[expose] public section
namespace EFLM33Root29
open EFL13Geometry EFLMask EFLTwoFivesTwoQuads
def fixed : List Nat := [30, 480, 7680, 259, 4226, 2114, 1058, 514]
set_option maxHeartbeats 0 in
theorem physical (Q : Family) (lin : Linear Q) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (required : ∀ a ∈ fixed, encoded Q a)
    (long : ∀ L ∈ Q, 4 ≤ L.card → EFLMask.mask L ∈ fixed) : EFL13Completion.Colorable Q :=
  EFL13M33Three.of_root_domain Q lin size fixed active129 required long
    (by decide +kernel) rootColor129
end EFLM33Root29

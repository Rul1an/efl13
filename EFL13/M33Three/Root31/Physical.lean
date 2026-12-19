module
public import EFL13.M33Three.ColourFamily
public import EFL13.M33Three.Root31.Color131
@[expose] public section
namespace EFLM33Root31
open EFL13Geometry EFLMask EFLTwoFivesTwoQuads
def fixed : List Nat := [30, 480, 7680, 4354, 2178, 1090, 546, 3]
set_option maxHeartbeats 0 in
theorem physical (Q : Family) (lin : Linear Q) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (required : ∀ a ∈ fixed, encoded Q a)
    (long : ∀ L ∈ Q, 4 ≤ L.card → EFLMask.mask L ∈ fixed) : EFL13Completion.Colorable Q :=
  EFL13M33Three.of_root_domain Q lin size fixed active131 required long
    (by decide +kernel) rootColor131
end EFLM33Root31

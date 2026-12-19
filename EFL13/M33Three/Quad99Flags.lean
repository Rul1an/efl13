module
public import EFL13.M33Three.TwoQuadTypes
@[expose] public section
namespace EFLQuadFlags
open EFLTwoQuadTypes
def extraShort (a b : Nat) (r : List Nat) : Bool :=
  r.contains a && r.contains b && r.all (fun m => m == a || m == b || decide ((List.finRange 13).countP (fun i => m.testBit i.val) ≤ 3))

set_option maxHeartbeats 0 in
theorem shapes0 : roots0.all (extraShort 15 240) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shapes1 : roots1.all (extraShort 15 120) = true := by decide +kernel

end EFLQuadFlags

module
import all Mathlib.Data.List.Sort
public import EFL13.MixedLongDec10.D3_1
public import EFL13.MixedLongDec10.T4
@[expose] public section

namespace EFLMixedLong
open EFLOuter
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k3_1 : d3_1.all (parentOK tab4 4) = true := by decide +kernel
end EFLMixedLong

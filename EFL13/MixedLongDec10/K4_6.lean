module
import all Mathlib.Data.List.Sort
public import EFL13.MixedLongDec10.D4_6
public import EFL13.MixedLongDec10.T5
@[expose] public section

namespace EFLMixedLong
open EFLOuter
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k4_6 : d4_6.all (parentOK tab5 4) = true := by decide +kernel
end EFLMixedLong

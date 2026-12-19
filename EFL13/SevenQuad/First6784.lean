module
import all Mathlib.Data.List.Sort
public import EFL13.SevenQuad.Core
@[expose] public section

namespace EFLSevenQuads
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem empties : emptySecondsOK 6784 [] = true := by decide +kernel
theorem first_6784 : FirmFirst 6784 := by
  refine ⟨[], empties, ?_⟩
  intro b hb
  simp at hb
end EFLSevenQuads

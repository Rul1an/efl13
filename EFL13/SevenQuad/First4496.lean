module
import all Mathlib.Data.List.Sort
public import EFL13.SevenQuad.Core
@[expose] public section

namespace EFLSevenQuads
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem empties : emptySecondsOK 4496 [] = true := by decide +kernel
theorem first_4496 : FirmFirst 4496 := by
  refine ⟨[], empties, ?_⟩
  intro b hb
  simp at hb
end EFLSevenQuads

module
public import EFL13.SixQuad.NFData0
@[expose] public section

namespace EFLLeeg15
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- Geval 0: elke toelaatbare extra quad staat in de kandidatenlijst. -/
theorem cand0 : ∀ t : Line, condC 0 (ofMask (base0.getD 1 0)) (ofMask (base0.getD 2 0)) t = true →
    t ∈ cands0 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- Geval 0: elke aanvulling (gefilterde 3-deellijst) heeft een geldige getuige. -/
theorem wits0 : allPairs (witOK base0) ((cands0.sublistsLen 3).filter (compat 0)) wit0 = true := by
  decide

end EFLLeeg15

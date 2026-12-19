module
public import EFL13.SixQuad.NFData6
@[expose] public section

namespace EFLLeeg15
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- Geval 6: elke toelaatbare extra quad staat in de kandidatenlijst. -/
theorem cand6 : ∀ t : Line, condC 6 (ofMask (base6.getD 1 0)) (ofMask (base6.getD 2 0)) t = true →
    t ∈ cands6 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- Geval 6: elke aanvulling (gefilterde 3-deellijst) heeft een geldige getuige. -/
theorem wits6 : allPairs (witOK base6) ((cands6.sublistsLen 3).filter (compat 6)) wit6 = true := by
  decide

end EFLLeeg15

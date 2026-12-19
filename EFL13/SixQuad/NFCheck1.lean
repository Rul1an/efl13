module
public import EFL13.SixQuad.NFData1
@[expose] public section

namespace EFLLeeg15
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- Geval 1: elke toelaatbare extra quad staat in de kandidatenlijst. -/
theorem cand1 : ∀ t : Line, condC 1 (ofMask (base1.getD 1 0)) (ofMask (base1.getD 2 0)) t = true →
    t ∈ cands1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- Geval 1: elke aanvulling (gefilterde 3-deellijst) heeft een geldige getuige. -/
theorem wits1 : allPairs (witOK base1) ((cands1.sublistsLen 3).filter (compat 1)) wit1 = true := by
  decide

end EFLLeeg15

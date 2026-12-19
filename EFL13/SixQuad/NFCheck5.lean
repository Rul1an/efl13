module
public import EFL13.SixQuad.Case5.Integrated
@[expose] public section

namespace EFLLeeg15
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- Geval 5: elke toelaatbare extra quad staat in de kandidatenlijst. -/
theorem cand5 : ∀ t : Line, condC 5 (ofMask (base5.getD 1 0)) (ofMask (base5.getD 2 0)) t = true →
    t ∈ cands5 := FastNF.cand5

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- Geval 5: elke aanvulling (gefilterde 3-deellijst) heeft een geldige getuige. -/
theorem wits5 : allPairs (witOK base5) ((cands5.sublistsLen 3).filter (compat 5)) wit5 = true := FastNF.wits5

end EFLLeeg15

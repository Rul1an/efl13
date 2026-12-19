module
public import EFL13.SixQuad.Case4.Integrated
@[expose] public section

namespace EFLLeeg15
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- Geval 4: elke toelaatbare extra quad staat in de kandidatenlijst. -/
theorem cand4 : ∀ t : Line, condC 4 (ofMask (base4.getD 1 0)) (ofMask (base4.getD 2 0)) t = true →
    t ∈ cands4 := FastNF.cand4

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- Geval 4: elke aanvulling (gefilterde 3-deellijst) heeft een geldige getuige. -/
theorem wits4 : allPairs (witOK base4) ((cands4.sublistsLen 3).filter (compat 4)) wit4 = true := FastNF.wits4

end EFLLeeg15

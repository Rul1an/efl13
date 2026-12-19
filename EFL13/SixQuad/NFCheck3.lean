module
public import EFL13.SixQuad.Case3.Integrated
@[expose] public section

namespace EFLLeeg15
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- Geval 3: elke toelaatbare extra quad staat in de kandidatenlijst. -/
theorem cand3 : ∀ t : Line, condC 3 (ofMask (base3.getD 1 0)) (ofMask (base3.getD 2 0)) t = true →
    t ∈ cands3 := FastNF.cand3

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- Geval 3: elke aanvulling (gefilterde 3-deellijst) heeft een geldige getuige. -/
theorem wits3 : allPairs (witOK base3) ((cands3.sublistsLen 3).filter (compat 3)) wit3 = true := FastNF.wits3

end EFLLeeg15

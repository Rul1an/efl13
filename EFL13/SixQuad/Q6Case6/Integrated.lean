module
public import EFL13.SixQuad.Q6Bridge
public import EFL13.SixQuad.Q6Case6.Ground
@[expose] public section

namespace EFLQ6
open Finset EFLLeeg15
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem candidate6 : CandidateCover 6 Q6Case6.cs := by unfold CandidateCover; decide

theorem cover6 (T : Finset Line) (ht : Form 6 T) :
    ∃ e : Equiv.Perm P, ∃ c : EFLSK.Cert, c.StarCheck ∧
      (sk (base 6) ∪ T).map (lineEmb e) = c.lines := by
  have hm : Q6ModelData.masks = certificateMasks := rfl
  have hb : Q6Case6.bs = base 6 := rfl
  have ht' := Q6Case6.result
  rw [hm, hb] at ht'
  exact cover_case 6 Q6Case6.cs Q6Case6.allWitnesses candidate6 (by decide) ht' T ht

end EFLQ6

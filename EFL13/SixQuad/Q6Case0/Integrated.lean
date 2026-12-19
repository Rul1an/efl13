module
public import EFL13.SixQuad.Q6Bridge
public import EFL13.SixQuad.Q6Case0.Ground
@[expose] public section

namespace EFLQ6
open Finset EFLLeeg15
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem candidate0 : CandidateCover 0 Q6Case0.cs := by unfold CandidateCover; decide

theorem cover0 (T : Finset Line) (ht : Form 0 T) :
    ∃ e : Equiv.Perm P, ∃ c : EFLSK.Cert, c.StarCheck ∧
      (sk (base 0) ∪ T).map (lineEmb e) = c.lines := by
  have hm : Q6ModelData.masks = certificateMasks := rfl
  have hb : Q6Case0.bs = base 0 := rfl
  have ht' := Q6Case0.result
  rw [hm, hb] at ht'
  exact cover_case 0 Q6Case0.cs Q6Case0.allWitnesses candidate0 (by decide) ht' T ht

end EFLQ6

module
public import EFL13.SixQuad.Q6Bridge
public import EFL13.SixQuad.Q6Case4.Ground
@[expose] public section

namespace EFLQ6
open Finset EFLLeeg15
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem candidate4 : CandidateCover 4 Q6Case4.cs := by
  unfold CandidateCover
  decide

theorem cover4 (T : Finset Line) (ht : Form 4 T) :
    ∃ e : Equiv.Perm P, ∃ c : EFLSK.Cert, c.StarCheck ∧
      (sk (base 4) ∪ T).map (lineEmb e) = c.lines := by
  have hm : Q6ModelData.masks = certificateMasks := rfl
  have hb : Q6Case4.bs = base 4 := rfl
  have ht' := Q6Case4.result
  rw [hm, hb] at ht'
  exact cover_case 4 Q6Case4.cs Q6Case4.allWitnesses candidate4 (by decide) ht' T ht

end EFLQ6

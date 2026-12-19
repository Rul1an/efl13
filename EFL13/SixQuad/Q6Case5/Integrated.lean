module
public import EFL13.SixQuad.Q6Bridge
public import EFL13.SixQuad.Q6Case5.Ground
@[expose] public section

namespace EFLQ6
open Finset EFLLeeg15
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem candidate5 : CandidateCover 5 Q6Case5.cs := by
  unfold CandidateCover
  decide

theorem cover5 (T : Finset Line) (ht : Form 5 T) :
    ∃ e : Equiv.Perm P, ∃ c : EFLSK.Cert, c.StarCheck ∧
      (sk (base 5) ∪ T).map (lineEmb e) = c.lines := by
  have hm : Q6ModelData.masks = certificateMasks := rfl
  have hb : Q6Case5.bs = base 5 := rfl
  have ht' := Q6Case5.result
  rw [hm, hb] at ht'
  exact cover_case 5 Q6Case5.cs Q6Case5.allWitnesses candidate5 (by decide) ht' T ht

end EFLQ6

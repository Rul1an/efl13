module
public import EFL13.SixQuad.Q6Bridge
public import EFL13.SixQuad.Q6Case3.Ground
@[expose] public section

namespace EFLQ6
open Finset EFLLeeg15
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem candidate3 : CandidateCover 3 Q6Case3.cs := by
  unfold CandidateCover
  decide

theorem cover3 (T : Finset Line) (ht : Form 3 T) :
    ∃ e : Equiv.Perm P, ∃ c : EFLSK.Cert, c.StarCheck ∧
      (sk (base 3) ∪ T).map (lineEmb e) = c.lines := by
  have hm : Q6ModelData.masks = certificateMasks := rfl
  have hb : Q6Case3.bs = base 3 := rfl
  have ht' := Q6Case3.result
  rw [hm, hb] at ht'
  exact cover_case 3 Q6Case3.cs Q6Case3.allWitnesses candidate3 (by decide) ht' T ht

end EFLQ6

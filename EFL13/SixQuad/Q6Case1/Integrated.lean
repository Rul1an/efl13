module
public import EFL13.SixQuad.Q6Bridge
public import EFL13.SixQuad.Q6Case1.Ground
@[expose] public section

namespace EFLQ6
open Finset EFLLeeg15
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem candidate1 : CandidateCover 1 Q6Case1.cs := by unfold CandidateCover; decide

theorem cover1 (T : Finset Line) (ht : Form 1 T) :
    ∃ e : Equiv.Perm P, ∃ c : EFLSK.Cert, c.StarCheck ∧
      (sk (base 1) ∪ T).map (lineEmb e) = c.lines := by
  have hm : Q6ModelData.masks = certificateMasks := rfl
  have hb : Q6Case1.bs = base 1 := rfl
  have ht' := Q6Case1.result
  rw [hm, hb] at ht'
  exact cover_case 1 Q6Case1.cs Q6Case1.allWitnesses candidate1 (by decide) ht' T ht

end EFLQ6

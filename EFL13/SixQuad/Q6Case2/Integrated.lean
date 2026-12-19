module
public import EFL13.SixQuad.Q6Bridge
public import EFL13.SixQuad.Q6Case2.Ground
@[expose] public section

namespace EFLQ6
open Finset EFLLeeg15
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem candidate2 : CandidateCover 2 Q6Case2.cs := by unfold CandidateCover; decide

theorem cover2 (T : Finset Line) (ht : Form 2 T) :
    ∃ e : Equiv.Perm P, ∃ c : EFLSK.Cert, c.StarCheck ∧
      (sk (base 2) ∪ T).map (lineEmb e) = c.lines := by
  have hm : Q6ModelData.masks = certificateMasks := rfl
  have hb : Q6Case2.bs = base 2 := rfl
  have ht' := Q6Case2.result
  rw [hm, hb] at ht'
  exact cover_case 2 Q6Case2.cs Q6Case2.allWitnesses candidate2 (by decide) ht' T ht

end EFLQ6

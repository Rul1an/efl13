module
public import EFL13.SixQuad.NFBridge
public import EFL13.SixQuad.Case5.Ground
public import EFL13.SixQuad.NFData5
public import EFL13.SixQuad.Normaal15
@[expose] public section

namespace EFLLeeg15.FastNF

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem cand5 :
    ∀ t : Line, condC 5 (ofMask (base5.getD 1 0)) (ofMask (base5.getD 2 0)) t = true →
      t ∈ cands5 := by decide

theorem wits5 :
    allPairs (witOK base5) ((cands5.sublistsLen 3).filter (compat 5)) wit5 = true := by
  have hc : Case5.cs.map ofMask = cands5 := rfl
  have hb : Case5.base = base5 := rfl
  have hr : Case5.representativeMasks = reps := rfl
  have hw : Case5.allWitnesses = wit5 := rfl
  have hp := Case5.result
  rw [hr] at hp
  have hv := certified 5 Case5.base Case5.cs Case5.allWitnesses hp
  rw [hc, hb, hw] at hv
  exact hv

/-- The project normalization step accepts the replacement checks unchanged. -/
theorem step5 {S : Finset Line} {F A B : Line} (hS : Skelet15 S)
    (hF : S.filter (fun L => L.card = 5) = {F})
    (hA : A ∈ S) (hA4 : A.card = 4) (hB : B ∈ S) (hB4 : B.card = 4) (hAB : A ≠ B)
    (hk : geval F A B = 5) (hor : (B ∩ F).card ≤ (A ∩ F).card)
    (hmin : ∀ X ∈ S, ∀ Y ∈ S, X.card = 4 → Y.card = 4 → X ≠ Y → 5 ≤ geval F X Y) :
    ∃ σ : Equiv.Perm P, ∃ K ∈ reps, S = (sk K).map (lineEmb σ) :=
  stapNorm 5 base5 cands5 wit5 cand5 wits5 (by decide) (by decide) (by decide)
    hS hF hA hA4 hB hB4 hAB hk hor hmin


end EFLLeeg15.FastNF

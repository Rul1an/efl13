module
public import EFL13.SixQuad.NFBridge
public import EFL13.SixQuad.Case4.Ground
public import EFL13.SixQuad.NFData4
public import EFL13.SixQuad.Normaal15
@[expose] public section

namespace EFLLeeg15.FastNF

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem cand4 :
    ∀ t : Line, condC 4 (ofMask (base4.getD 1 0)) (ofMask (base4.getD 2 0)) t = true →
      t ∈ cands4 := by decide

theorem wits4 :
    allPairs (witOK base4) ((cands4.sublistsLen 3).filter (compat 4)) wit4 = true := by
  have hc : Case4.cs.map ofMask = cands4 := rfl
  have hb : Case4.base = base4 := rfl
  have hr : Case4.representativeMasks = reps := rfl
  have hw : Case4.allWitnesses = wit4 := rfl
  have hp := Case4.result
  rw [hr] at hp
  have hv := certified 4 Case4.base Case4.cs Case4.allWitnesses hp
  rw [hc, hb, hw] at hv
  exact hv

/-- The project normalization step accepts the replacement checks unchanged. -/
theorem step4 {S : Finset Line} {F A B : Line} (hS : Skelet15 S)
    (hF : S.filter (fun L => L.card = 5) = {F})
    (hA : A ∈ S) (hA4 : A.card = 4) (hB : B ∈ S) (hB4 : B.card = 4) (hAB : A ≠ B)
    (hk : geval F A B = 4) (hor : (B ∩ F).card ≤ (A ∩ F).card)
    (hmin : ∀ X ∈ S, ∀ Y ∈ S, X.card = 4 → Y.card = 4 → X ≠ Y → 4 ≤ geval F X Y) :
    ∃ σ : Equiv.Perm P, ∃ K ∈ reps, S = (sk K).map (lineEmb σ) :=
  stapNorm 4 base4 cands4 wit4 cand4 wits4 (by decide) (by decide) (by decide)
    hS hF hA hA4 hB hB4 hAB hk hor hmin


end EFLLeeg15.FastNF

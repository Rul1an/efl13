module
public import EFL13.SixQuad.NFBridge
public import EFL13.SixQuad.Case3.Ground
public import EFL13.SixQuad.NFData3
public import EFL13.SixQuad.Normaal15
@[expose] public section

namespace EFLLeeg15.FastNF

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem cand3 :
    ∀ t : Line, condC 3 (ofMask (base3.getD 1 0)) (ofMask (base3.getD 2 0)) t = true →
      t ∈ cands3 := by decide

theorem wits3 :
    allPairs (witOK base3) ((cands3.sublistsLen 3).filter (compat 3)) wit3 = true := by
  have hc : Case3.cs.map ofMask = cands3 := rfl
  have hb : Case3.base = base3 := rfl
  have hr : Case3.representativeMasks = reps := rfl
  have hw : Case3.allWitnesses = wit3 := rfl
  have hp := Case3.result
  rw [hr] at hp
  have hv := certified 3 Case3.base Case3.cs Case3.allWitnesses hp
  rw [hc, hb, hw] at hv
  exact hv

/-- The project normalization step accepts the replacement checks unchanged. -/
theorem step3 {S : Finset Line} {F A B : Line} (hS : Skelet15 S)
    (hF : S.filter (fun L => L.card = 5) = {F})
    (hA : A ∈ S) (hA4 : A.card = 4) (hB : B ∈ S) (hB4 : B.card = 4) (hAB : A ≠ B)
    (hk : geval F A B = 3) (hor : (B ∩ F).card ≤ (A ∩ F).card)
    (hmin : ∀ X ∈ S, ∀ Y ∈ S, X.card = 4 → Y.card = 4 → X ≠ Y → 3 ≤ geval F X Y) :
    ∃ σ : Equiv.Perm P, ∃ K ∈ reps, S = (sk K).map (lineEmb σ) :=
  stapNorm 3 base3 cands3 wit3 cand3 wits3 (by decide) (by decide) (by decide)
    hS hF hA hA4 hB hB4 hAB hk hor hmin


end EFLLeeg15.FastNF

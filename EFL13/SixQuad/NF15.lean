module
public import EFL13.SixQuad.Normaal15
public import EFL13.SixQuad.NFCheck0
public import EFL13.SixQuad.NFCheck1
public import EFL13.SixQuad.NFCheck2
public import EFL13.SixQuad.NFCheck3
public import EFL13.SixQuad.NFCheck4
public import EFL13.SixQuad.NFCheck5
public import EFL13.SixQuad.NFCheck6
@[expose] public section

/-!
# NF15 bewezen, en het profiel m = 20, t = 12, q = 5, f = 1 is leeg

`nf15`: elk skelet met één vijf en vijf quads is een puntpermutatie van een van de 28
vertegenwoordigers. Kies het paar quads met het kleinste geval (`Finset.exists_min_image` over
`offDiag`), oriënteer het, en pas `stapNorm` toe met de kernelcontroles van dat geval.
-/

namespace EFLLeeg15
open Finset

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nf15 : NF15 := by
  intro S hS
  have hS' := hS
  obtain ⟨hsz, hlin, h5, h4⟩ := hS
  obtain ⟨F, hF⟩ := card_eq_one.mp h5
  set Qs := S.filter (fun L => L.card = 4) with hQs
  have hne : Qs.offDiag.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by rw [h4]; omega : 1 < Qs.card)
    exact ⟨(a, b), mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
  obtain ⟨⟨A0, B0⟩, hp, hpmin⟩ := exists_min_image Qs.offDiag (fun p => geval F p.1 p.2) hne
  obtain ⟨hA0, hB0, hAB0⟩ := mem_offDiag.mp hp
  have hmin0 : ∀ X ∈ S, ∀ Y ∈ S, X.card = 4 → Y.card = 4 → X ≠ Y → geval F A0 B0 ≤ geval F X Y := by
    intro X hX Y hY hX4 hY4 hXY
    exact hpmin (X, Y) (mem_offDiag.mpr ⟨mem_filter.mpr ⟨hX, hX4⟩, mem_filter.mpr ⟨hY, hY4⟩, hXY⟩)
  -- het geval van één geörienteerd minimaal paar
  have main : ∀ A B : Line, A ∈ Qs → B ∈ Qs → A ≠ B → (B ∩ F).card ≤ (A ∩ F).card →
      geval F A B = geval F A0 B0 → ∃ σ : Equiv.Perm P, ∃ K ∈ reps, S = (sk K).map (lineEmb σ) := by
    intro A B hA hB hAB hor heq
    obtain ⟨hAS, hA4⟩ := mem_filter.mp hA
    obtain ⟨hBS, hB4⟩ := mem_filter.mp hB
    have hFm : F ∈ S.filter (fun L => L.card = 5) := by rw [hF]; exact mem_singleton_self F
    obtain ⟨hFS, hF5⟩ := mem_filter.mp hFm
    have neF : ∀ {X : Line}, X.card = 4 → X ≠ F := fun hX e => by rw [e, hF5] at hX; omega
    obtain ⟨h6, -⟩ := pat_of_geval (hlin A hAS F hFS (neF hA4)) (hlin B hBS F hFS (neF hB4))
      (hlin A hAS B hBS hAB) hor
    obtain ⟨k, hk⟩ : ∃ k, geval F A B = k := ⟨_, rfl⟩
    have hmin : ∀ X ∈ S, ∀ Y ∈ S, X.card = 4 → Y.card = 4 → X ≠ Y → k ≤ geval F X Y := by
      intro X hX Y hY hX4 hY4 hXY; rw [← hk, heq]; exact hmin0 X hX Y hY hX4 hY4 hXY
    rw [hk] at h6
    interval_cases k
    · exact stapNorm 0 base0 cands0 wit0 cand0 wits0 (by decide) (by decide) (by decide)
        hS' hF hAS hA4 hBS hB4 hAB hk hor hmin
    · exact stapNorm 1 base1 cands1 wit1 cand1 wits1 (by decide) (by decide) (by decide)
        hS' hF hAS hA4 hBS hB4 hAB hk hor hmin
    · exact stapNorm 2 base2 cands2 wit2 cand2 wits2 (by decide) (by decide) (by decide)
        hS' hF hAS hA4 hBS hB4 hAB hk hor hmin
    · exact stapNorm 3 base3 cands3 wit3 cand3 wits3 (by decide) (by decide) (by decide)
        hS' hF hAS hA4 hBS hB4 hAB hk hor hmin
    · exact stapNorm 4 base4 cands4 wit4 cand4 wits4 (by decide) (by decide) (by decide)
        hS' hF hAS hA4 hBS hB4 hAB hk hor hmin
    · exact stapNorm 5 base5 cands5 wit5 cand5 wits5 (by decide) (by decide) (by decide)
        hS' hF hAS hA4 hBS hB4 hAB hk hor hmin
    · exact stapNorm 6 base6 cands6 wit6 cand6 wits6 (by decide) (by decide) (by decide)
        hS' hF hAS hA4 hBS hB4 hAB hk hor hmin
  by_cases hor : (B0 ∩ F).card ≤ (A0 ∩ F).card
  · exact main A0 B0 hA0 hB0 hAB0 hor rfl
  · exact main B0 A0 hB0 hA0 (Ne.symm hAB0) (by omega) (geval_symm F B0 A0)

/-- **Het profiel m = 20, t = 12, q = 5, f = 1 is leeg.** Er is geen lineaire ruimte op 13 punten
met lijnen van twee tot vijf punten, precies één vijfpuntslijn, precies vijf vierpuntslijnen en
precies twee paarlijnen. (Bij één vijf en vijf quads zijn twee paarlijnen gelijkwaardig met twaalf
triples, dus met m = 20; zie `profiel_m20_leeg` hieronder.) -/
theorem profiel_leeg_onvoorwaardelijk {Q : Finset Line} (h : Ruimte Q) (le5 : ∀ L ∈ Q, L.card ≤ 5)
    (h5 : (Q.filter (fun L => L.card = 5)).card = 1)
    (h4 : (Q.filter (fun L => L.card = 4)).card = 5) : False :=
  profiel_leeg nf15 h le5 h5 h4

end EFLLeeg15

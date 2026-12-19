module
public import EFL13.R6.C1K7
@[expose] public section

/-!
# Volledige sluiting van c1 én heel K = 0 (c0 ∪ c1) in de Lean 4-kernel

Antigravity — Gemini 4 Neon (Extra High), 7 december 2026. Privé.

Samenvoeging van:
* `c1_colorable_d6_le2` (`C1Cases.lean`: `|D6| ∈ {0, 1, 2}`),
* `c1_colorable_d6_eq3` (`C1Cases.lean`: `|D6| = 3`, ruimte 20),
* `c1_colorable_d6_eq4` (`C1D6Four.lean`: `|D6| = 4`, ruimte 22),
* `c1_colorable_d6_eq7` (`C1K7.lean`: `|D6| = 7`, K₇, inclusief `u = 6`),
* `d6_card_ne_five_six` (`C1D6.lean`: `|D6| ∉ {5, 6}`),
* `EFL13K0Census.c0_colorable` (`K0Census.lean`: heel `c0`, `K = 0 ∧ u = 0`).

Dit levert twee onvoorwaardelijke hoofdstellingen (zonder `EnumHyp`, zonder catalogus, zonder
`37 ≤ F.card ≤ 54`, uitsluitend `[propext, Classical.choice, Quot.sound]`):

1. `c1_colorable`: sluit heel `c1` (`K F L = 0 ∧ 0 < u F L`, alle 338.992.109 configuraties).
2. `k0_colorable`: sluit heel `K F L = 0` (`c0 ∪ c1`, alle 2.377.388.739 configuraties — 92,49 %
   van de hele rang-6-lange tak op dertien punten).
-/

namespace EFL13C1Census
open Finset LL EFL13C9Census EFL13K0Census

section Main
variable {F : Finset Line} {L : Line}

/-- **Hoofdstelling (sluiting van heel c1).**
Elke lineaire ruimte `F` op dertien punten met een 6-lijn `L ∈ F` waarvoor `C1 F L`
(`K F L = 0 ∧ 0 < u F L`) geldt, is 13-kleurbaar. -/
theorem c1_colorable (g : Space F) (hL : L ∈ F) (h6 : L.card = 6) (hc : C1 F L) :
    EFL13Completion.Colorable F := by
  have hD6_le7 : (D6 F L).card ≤ 7 :=
    (card_le_card (filter_subset _ _)).trans (by rw [card_outside_seven h6])
  obtain ⟨hne5, hne6⟩ := d6_card_ne_five_six g h6
  have hcases : (D6 F L).card ≤ 2 ∨ (D6 F L).card = 3 ∨
      (D6 F L).card = 4 ∨ (D6 F L).card = 7 := by omega
  rcases hcases with hle2 | h3 | h4 | h7
  · exact c1_colorable_d6_le2 g hL h6 hc.1 hc.2 hle2
  · exact c1_colorable_d6_eq3 g hL h6 hc.1 hc.2 h3
  · exact c1_colorable_d6_eq4 g hL h6 hc.1 hc.2 h4
  · exact c1_colorable_d6_eq7 g hL h6 hc.1 hc.2 h7

/-- **Hoofdstelling (volledige sluiting van heel K = 0: c0 ∪ c1).**
Elke lineaire ruimte `F` op dertien punten met een 6-lijn `L ∈ F` en `K F L = 0`
is 13-kleurbaar. -/
theorem k0_colorable (g : Space F) (hL : L ∈ F) (h6 : L.card = 6) (hK : K F L = 0) :
    EFL13Completion.Colorable F := by
  by_cases hu0 : u F L = 0
  · exact c0_colorable g hL h6 ⟨hK, hu0⟩
  · exact c1_colorable g hL h6 ⟨hK, by omega⟩

end Main


end EFL13C1Census

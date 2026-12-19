module
public import EFL13.TwelvePairs.Full
public import EFL13.M32Double.Geometry
@[expose] public section
namespace EFLM32Double
open Finset EFL13Geometry EFLTwelvePairs
private instance : Regime 2 where
  fewQuads := by decide
  odd6 := by
    intro Q g cap q2
    obtain ⟨U,V,ne,eq⟩ := card_eq_two.mp q2
    have low := EFLM30Two.Normal.odds_two g cap ne eq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at low
    change 6 ≤ (EFLMixedPairs.oddSites (EFLMixedPairs.pairs Q)).card
    omega
  first := exception2829
  second := exception15585

theorem profile32 (Q : Family) (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4)
    (p12 : count Q 2 = 12) (q2 : count Q 4 = 2) (few : count Q 3 ≤ 18) : EFL13Completion.Colorable Q :=
  EFLTwelvePairs.Full.all_spaces Q g cap p12 q2 few
end EFLM32Double

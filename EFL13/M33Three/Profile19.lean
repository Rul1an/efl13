module
public import EFL13.M33Three.Profile30
public import EFL13.M33Three.FiveVacancyFinal
public import EFL13.M33Three.FiveMoreStep
@[expose] public section

namespace Erdos19.Profile19
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Stars
open EFL13M33Three.Outside EFL13M33Three.TenLinkedGrowth Finset

def pending := Profile30.pending.filter Vacancy.Flex.Step19.retain
theorem exactRows : pending = Vacancy.Flex.Step19.residual := by
  rw [pending,Profile30.exactRows]
  exact Vacancy.Flex.Step19.counts.1

def Needed := TwoCut.Cases pending additionalShortCase closedExtra
    smallPairProjection oneUnusedPairProjection nonRest5
    (fun Q => PureRestrictions Q ∧ ShortPure.Required Q ∧ Profile32Sharp.Short Q)

theorem graph (remaining : Needed) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply Profile30.graph
  intro Q sz lin cov cap mem a b c d e f
  rcases Vacancy.Flex.Step19.advance (Vacancy.through60 Vacancy.lastFive) sz lin cap (rs := Profile30.pending) mem with done | kept
  · exact done
  exact remaining Q sz lin cov cap kept a b c d e f

end Erdos19.Profile19

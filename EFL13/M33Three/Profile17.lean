module
public import EFL13.M33Three.Profile18
public import EFL13.M33Three.Profile17Pass
public import EFL13.M33Three.QuadNinePairFinal
public import EFL13.M33Three.QuadNineSixMassReady
public import EFL13.M33Three.QuadNineSevenUp
@[expose] public section
namespace EFL13M33Three.QuadNine
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family Linear count)
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 4200000
theorem sevenChecked : AtSeven := fun S n => S.allSeven n
theorem Quad.eighteenDirect {F : Family} {L : Line} (S : Quad F L)
    (total : count F 3 = 18) : Colorable F :=
  S.eighteenVia total pairCover sixMassReady sevenChecked

theorem onlyQuad18Direct {Q : Family} {L : Line}
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : count Q 3 = 18) : Colorable Q := by
  have S := makeQuad sz lin hl four cap (by omega)
  apply of_completion
  apply S.eighteenDirect
  have same : (completion Q).filter (fun M => M.card = 3) = Q.filter (fun M => M.card = 3) := by
    refine Subset.antisymm ?_ (filter_subset_filter _ (subset_completion Q))
    intro M h
    obtain ⟨m,c⟩ := mem_filter.mp h
    rcases mem_union.mp m with old|new
    · exact mem_filter.mpr ⟨old,c⟩
    · have := (mem_missing.mp new).1
      omega
  unfold count
  rw [same]
  exact many
end EFL13M33Three.QuadNine

namespace Erdos19.Profile17
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three
open EFL13M33Stars EFL13M33Three.Outside EFL13M33Three.TenLinkedGrowth Finset
set_option maxHeartbeats 4800000
abbrev pending := Profile17Pass.pending
def Needed := TwoCut.Cases pending additionalShortCase closedExtra
    smallPairProjection oneUnusedPairProjection nonRest5
    (fun Q => PureRestrictions Q ∧ ShortPure.Required Q ∧ Profile32Sharp.Short Q ∧ QuadNine.Bounded Q)
theorem listed : Profile18.pending = Profile17Pass.prior := by
  unfold Profile18.pending
  rw [Profile19.exactRows]
  decide +kernel
theorem exactRows : pending.length = 17 ∧ pending.Nodup ∧
    Profile18.pending = (37,18,18,1,0) :: pending := by
  rw [listed]
  exact Profile17Pass.exactRows
theorem graph (remaining : Needed) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply Profile18.graph
  intro Q sz lin cov cap mem a b c d e f
  rw [listed] at mem
  rcases Profile17Pass.advance QuadNine.pairCover QuadNine.sixMassReady QuadNine.sevenChecked
    sz lin cov cap mem with yes | kept
  · exact yes
  exact remaining Q sz lin cov cap kept a b c d e f
end Erdos19.Profile17

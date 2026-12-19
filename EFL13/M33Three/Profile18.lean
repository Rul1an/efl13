module
public import EFL13.M33Three.Profile19Exterior
public import EFL13.M33Three.QuadNineDuoFinal
@[expose] public section

namespace Erdos19.Profile18
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Stars
open EFL13M33Three.Outside EFL13M33Three.TenLinkedGrowth Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000

def pending := Profile19.pending.filter (fun r => decide (r.1 ≠ 35))
def Needed := TwoCut.Cases pending additionalShortCase closedExtra
    smallPairProjection oneUnusedPairProjection nonRest5
    (fun Q => PureRestrictions Q ∧ ShortPure.Required Q ∧ Profile32Sharp.Short Q ∧ QuadNine.Bounded Q)

theorem exactRows : pending.length = 18 ∧ pending.Nodup ∧
    Profile19.pending = (35,15,19,1,0) :: pending := by
  rw [pending,Profile19.exactRows]
  decide +kernel

theorem graph (remaining : Needed) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply Profile19Exterior.graph
  intro Q sz lin cov cap mem a b c d e f
  rw [exactRows.2.2,List.mem_cons] at mem
  rcases mem with special | kept
  · simp only [TwoCut.row,Prod.mk.injEq] at special
    obtain ⟨_,_,n,q,zero⟩ := special
    have one : (Q.filter (fun L => L.card = 4)).card = 1 := q
    obtain ⟨L,u⟩ := card_pos.mp (show 0 < (Q.filter (fun L => L.card = 4)).card by omega)
    obtain ⟨l,h⟩ := mem_filter.mp u
    apply QuadNine.onlyQuad19Direct sz lin l h _ n
    intro M m ne
    have := cap M m
    by_contra! big
    by_cases four : M.card = 4
    · exact ne (card_le_one.mp one.le M (mem_filter.mpr ⟨m,four⟩) L u)
    have pos : 0 < count Q 5 := card_pos.mpr ⟨M,mem_filter.mpr ⟨m,by omega⟩⟩
    omega
  exact remaining Q sz lin cov cap kept a b c d e f

end Erdos19.Profile18

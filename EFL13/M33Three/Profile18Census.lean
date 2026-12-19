module
public import EFL13.M33Three.Profile18
public import EFL13.M33Three.QuadNineRowCensus
public import EFL13.M33Three.QuadNineCoreEnd
@[expose] public section

namespace Erdos19.Profile18Census
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Stars
open EFL13M33Three.Outside EFL13M33Three.TenLinkedGrowth Finset
open EFL13M33Three.Vacancy (outer)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
variable {Q : Family}

def Residual (Q : Family) : Prop :=
  (Q.card = 50 → ∃ p, degree Q p ≤ 2) ∧
  ((∀ L ∈ Q, L.card ≤ 3) → ∀ k : ℕ, k < 13 → (∀ p, k ≤ 2 * degree Q p + 1) →
    ¬ ∃ c : Line → Fin k, EFLFan.Valid (tri Q) c) ∧
  (∀ L, QuadNine.Quad Q L → ∃ b, (b = true ↔ QuadNine.Separated Q L) ∧
      ((outer Q L).card,b) ∈ QuadNine.Census.rest (count Q 3))

theorem fifty : ∀ r ∈ Profile18.pending, r.1 = 50 → r = (50,36,14,0,0) := by
  rw [Profile18.pending,Profile19.exactRows]
  decide +kernel

theorem restrict (sz : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (mem : TwoCut.row Q ∈ Profile18.pending)
    (fail : ¬ Colorable Q) : Residual Q := by
  refine ⟨?_,?_,fun L S => QuadNine.Census.remaining S fail⟩
  · intro n
    have eq := fifty (TwoCut.row Q) mem n
    simp only [TwoCut.row,Prod.mk.injEq] at eq
    obtain ⟨_,_,t,four,five⟩ := eq
    apply Regular.Core14.lowOfFailure lin sz _ t fail
    intro L h
    have := cap L h
    by_contra! big
    by_cases q : L.card = 4
    · have hp : 0 < count Q 4 := card_pos.mpr ⟨L,mem_filter.mpr ⟨h,q⟩⟩
      omega
    have hp : 0 < count Q 5 := card_pos.mpr ⟨L,mem_filter.mpr ⟨h,by omega⟩⟩
    omega
  intro small k lt low paint
  exact fail (Regular.Core14.enough lt lin sz small low paint)

def Needed := TwoCut.Cases Profile18.pending additionalShortCase closedExtra
    smallPairProjection oneUnusedPairProjection nonRest5
    (fun Q => PureRestrictions Q ∧ ShortPure.Required Q ∧ Profile32Sharp.Short Q ∧
      QuadNine.Bounded Q ∧ Residual Q)

theorem graph (remaining : Needed) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply Profile18.graph
  intro Q sz lin cov cap mem a b c d e f
  by_cases col : Colorable Q
  · exact col
  obtain ⟨u,v,w,x⟩ := f
  exact remaining Q sz lin cov cap mem a b c d e ⟨u,v,w,x,restrict sz lin cap mem col⟩

end Erdos19.Profile18Census

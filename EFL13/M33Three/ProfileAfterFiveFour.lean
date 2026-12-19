module
public import EFL13.M33Three.ProfileAfter34
public import EFL13.M33Three.GeomFiveQuad
public import EFL13.M33Three.PairProofVijfVrij.Conclusion
@[expose] public section

namespace EFLNextDec10
open EFL13Geometry EFL13Completion EFL13M33Stars EFL13M33Three.TwoAnchors

def withoutFiveFour := afterTwo34.filter fun r => !(r.2.2.2.1 == 1 && r.2.2.2.2 == 1)
def PendingWithoutFiveFour (Q : Family) :=
  (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ withoutFiveFour

theorem count56 : withoutFiveFour.length = 56 ∧ withoutFiveFour.Nodup ∧
    (withoutFiveFour.filter (fun t => t.2.2.2.2 = 1)).length = 11 := by decide +kernel

theorem reduceFiveFour (touch : EFL13M33Three.CoreSol (decoded [31,449]))
    (Q : Family) (sz : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (m : PendingTwo34 Q) :
    Colorable Q ∨ PendingWithoutFiveFour Q := by
  by_cases both : count Q 4 = 1 ∧ count Q 5 = 1
  · have away : EFL13M33Three.CoreSol awayCore := by
      rw [← away_decode]
      exact EFLPairProofVijfVrij.complete
    have meet : EFL13M33Three.CoreSol touchCore := by
      rw [← touch_decode]
      exact touch
    exact .inl (one_five_one_quad away meet Q sz lin cap both.1 both.2)
  · apply Or.inr
    apply List.mem_filter.mpr
    refine ⟨m,?_⟩
    change (!(count Q 4 == 1 && count Q 5 == 1)) = true
    by_cases four : count Q 4 = 1
    · have five : count Q 5 ≠ 1 := fun h => both ⟨four,h⟩
      simp [four,five]
    · simp [four]
end EFLNextDec10

namespace Erdos19
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Stars

theorem thirteen_from_56_profiles_and_touch
    (touch : CoreSol (decoded [31,449]))
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingWithoutFiveFour Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_two34
  intro Q sz lin cov cap mem a b small one nr
  rcases reduceFiveFour touch Q sz lin cap mem with yes | rest
  · exact yes
  · exact remaining Q sz lin cov cap rest a b small one nr
end Erdos19

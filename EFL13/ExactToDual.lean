module
public import EFL13.PairCompletion
public import EFL13.Bridge
@[expose] public section

namespace EFL13Completion
open EFL13Geometry

theorem dual_of_exact (sol : ExactColorable) : EFLBrug.DuaalKleurbaar 13 := by
  classical
  intro F size linear
  obtain ⟨c, proper⟩ := of_exact sol F size linear
  let color (L : Line) : ℕ := if h : L ∈ F then (c ⟨L,h⟩).val else 0
  refine ⟨color, ?_, ?_⟩
  · intro L hL
    simp [color, hL]
  · intro L hL M hM different meet equalColors
    obtain ⟨x, hx⟩ := meet
    have diff : (⟨L,hL⟩ : ↥F) ≠ ⟨M,hM⟩ := fun eq => different (congrArg Subtype.val eq)
    apply proper _ _ diff ⟨x, Finset.mem_inter.mp hx⟩
    apply Fin.ext
    simpa [color,hL,hM] using equalColors

theorem clique_of_exact (sol : ExactColorable) :
    ∀ (V : Type) (C : Erdos19.EFLConfig V 13), C.graph.chromaticNumber = 13 :=
  fun _ C => EFLBrug.chromaticNumber_eq_of_duaalKleurbaar C (dual_of_exact sol)

end EFL13Completion

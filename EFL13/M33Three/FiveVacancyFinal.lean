module
public import EFL13.M33Three.FiveVacancyLarge
public import EFL13.M33Three.FiveVacancyStep
public import EFL13.M33Three.FiveRes61Done
public import EFL13.M33Three.FiveRes62Done
public import EFL13.M33Three.FiveRes63Done
public import EFL13.M33Three.FiveRes64Done
public import EFL13.M33Three.FiveRes65Done

@[expose] public section

namespace EFL13M33Three.Vacancy
open EFLOuter8
set_option maxRecDepth 8192
theorem lastFive : Last5 := by
  intro n m lo hi
  have key : ∀ r ∈ allSpaces, 61 ≤ r.1 → r.1 ≤ 65 →
      r.2 = [7, 25, 42, 33, 65, 129, 18, 66, 130, 12, 20, 36, 68, 132, 72, 136, 48, 80, 144, 96, 160, 192] ∨
      r.2 = [7, 25, 97, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144, 160, 192] ∨
      r.2 = [7, 25, 98, 33, 65, 129, 10, 18, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144, 160, 192] ∨
      r.2 = [7, 25, 224, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144] ∨
      r.2 = [7, 25, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144, 96, 160, 192] := by decide +kernel
  rcases key n m lo hi with e|e|e|e|e
  · rw [e];exact R61.done
  · rw [e];exact R62.done
  · rw [e];exact R63.done
  · rw [e];exact R64.done
  · rw [e];exact R65.done

theorem fiveSolved : Step.Solved := by
  intro F L S
  exact fromLast5 S lastFive

end EFL13M33Three.Vacancy

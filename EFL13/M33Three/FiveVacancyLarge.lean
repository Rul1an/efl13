module
public import EFL13.M33Three.FiveVacancyMid
public import EFL13.M33Three.FiveVacancyG55Done
public import EFL13.M33Three.FiveVacancyG56Done
public import EFL13.M33Three.FiveVacancyG57Done
public import EFL13.M33Three.FiveVacancyG58Done
public import EFL13.M33Three.FiveVacancyG59Done
public import EFL13.M33Three.FiveVacancyG60Done

@[expose] public section

namespace EFL13M33Three.Vacancy
open EFLOuter8
set_option maxRecDepth 8192
def Last5 : Prop := ∀ n ∈ allSpaces, 61 ≤ n.1 → n.1 ≤ 65 → CoversRows (sys n.2)

theorem through60 (rest : Last5) : Last11 := by
  intro n m lo hi
  by_cases h : 61 ≤ n.1
  · exact rest n m h hi
  have key : ∀ r ∈ allSpaces, 55 ≤ r.1 → r.1 < 61 →
      r.2 = [7, 25, 42, 52, 33, 65, 129, 18, 66, 130, 12, 68, 132, 72, 136, 80, 144, 96, 160, 192] ∨
      r.2 = [7, 25, 42, 76, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136, 48, 80, 144, 96, 160, 192] ∨
      r.2 = [7, 25, 42, 84, 33, 65, 129, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144, 96, 160, 192] ∨
      r.2 = [7, 25, 42, 193, 33, 18, 66, 130, 12, 20, 36, 68, 132, 72, 136, 48, 80, 144, 96, 160] ∨
      r.2 = [7, 25, 42, 196, 33, 65, 129, 18, 66, 130, 12, 20, 36, 72, 136, 48, 80, 144, 96, 160] ∨
      r.2 = [7, 25, 98, 168, 33, 65, 129, 10, 18, 130, 12, 20, 36, 68, 132, 72, 48, 80, 144, 192] := by decide +kernel
  rcases key n m lo (by omega) with e|e|e|e|e|e
  · rw [e];exact G55.done
  · rw [e];exact G56.done
  · rw [e];exact G57.done
  · rw [e];exact G58.done
  · rw [e];exact G59.done
  · rw [e];exact G60.done

theorem fromLast5 {F L} (S : Scene F L) (rest : Last5) :
    EFL13Completion.Colorable F := fromLast11 S (through60 rest)

end EFL13M33Three.Vacancy

module
public import EFL13.M33Three.FiveVacancyShort
public import EFL13.M33Three.FiveVacancyTree48
public import EFL13.M33Three.FiveVacancyTree49
public import EFL13.M33Three.FiveVacancyTree50
public import EFL13.M33Three.FiveVacancyTree51
public import EFL13.M33Three.FiveVacancyTree52
public import EFL13.M33Three.FiveVacancyTree53
public import EFL13.M33Three.FiveVacancyTree54

@[expose] public section

namespace EFL13M33Three.Vacancy
open EFLOuter8
set_option maxRecDepth 8192
def Last11 : Prop := ∀ n ∈ allSpaces, 55 ≤ n.1 → n.1 ≤ 65 → CoversRows (sys n.2)

theorem through54 (rest : Last11) : Last18 := by
  intro n m lo hi
  by_cases h : 55 ≤ n.1
  · exact rest n m h hi
  have key : ∀ r ∈ allSpaces, 48 ≤ r.1 → r.1 < 55 →
      r.2 = [7, 25, 42, 52, 76, 33, 65, 129, 18, 66, 130, 132, 136, 80, 144, 96, 160, 192] ∨
      r.2 = [7, 25, 42, 52, 193, 33, 18, 66, 130, 12, 68, 132, 72, 136, 80, 144, 96, 160] ∨
      r.2 = [7, 25, 42, 76, 112, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136, 144, 160, 192] ∨
      r.2 = [7, 25, 42, 76, 146, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80, 96, 160, 192] ∨
      r.2 = [7, 25, 42, 76, 176, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136, 80, 96, 192] ∨
      r.2 = [7, 25, 42, 84, 164, 33, 65, 129, 18, 66, 130, 12, 72, 136, 48, 144, 96, 192] ∨
      r.2 = [7, 25, 42, 84, 224, 33, 65, 129, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144] := by decide +kernel
  rcases key n m lo (by omega) with e|e|e|e|e|e|e
  · rw [e];exact rows48
  · rw [e];exact rows49
  · rw [e];exact rows50
  · rw [e];exact rows51
  · rw [e];exact rows52
  · rw [e];exact rows53
  · rw [e];exact rows54

theorem fromLast11 {F L} (S : Scene F L) (rest : Last11) :
    EFL13Completion.Colorable F := fromLast18 S (through54 rest)

end EFL13M33Three.Vacancy

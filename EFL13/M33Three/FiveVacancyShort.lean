module
public import EFL13.M33Three.FiveVacancyScope
public import EFL13.M33Three.FiveVacancyTree42
public import EFL13.M33Three.FiveVacancyTree43
public import EFL13.M33Three.FiveVacancyTree44
public import EFL13.M33Three.FiveVacancyTree45
public import EFL13.M33Three.FiveVacancyTree46
public import EFL13.M33Three.FiveVacancyTree47

@[expose] public section

namespace EFL13M33Three.Vacancy
open EFLOuter8
set_option maxRecDepth 8192
def Last18 : Prop := ∀ n ∈ allSpaces, 48 ≤ n.1 → n.1 ≤ 65 → CoversRows (sys n.2)

theorem firstTen (rest : Last18) : Remaining := by
  intro n m lo hi
  by_cases h : 48 ≤ n.1
  · exact rest n m h hi
  have key : ∀ r ∈ allSpaces, 42 ≤ r.1 → r.1 < 48 →
      r.2 = [7, 25, 42, 52, 76, 82, 33, 65, 129, 130, 132, 136, 144, 96, 160, 192] ∨
      r.2 = [7, 25, 42, 52, 76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192] ∨
      r.2 = [7, 25, 42, 52, 76, 193, 33, 18, 66, 130, 132, 136, 80, 144, 96, 160] ∨
      r.2 = [7, 25, 42, 76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192] ∨
      r.2 = [7, 25, 42, 76, 146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80] ∨
      r.2 = [7, 25, 42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] := by decide +kernel
  rcases key n m lo (by omega) with e|e|e|e|e|e
  · rw [e];exact rows42
  · rw [e];exact rows43
  · rw [e];exact rows44
  · rw [e];exact rows45
  · rw [e];exact rows46
  · rw [e];exact rows47

theorem fromLast18 {F L} (S : Scene F L) (rest : Last18) :
    EFL13Completion.Colorable F := fromRemaining S (firstTen rest)

end EFL13M33Three.Vacancy

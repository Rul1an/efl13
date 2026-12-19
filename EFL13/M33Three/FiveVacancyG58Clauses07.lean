module
public import EFL13.M33Three.FiveVacancyG58Base

@[expose] public section
namespace EFL13M33Three.Vacancy.G58
open EFLOuter8 EFLMask
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private theorem book211 : clauseBook blocks 7 11871859270709017634904121008949308618786936774592968501498531241764706543793081126317991709389632783012367610187191378583482342010802445262168601594950874548587898274265956352 [(12, 33), (12, 80), (18, 68), (18, 136), (20, 160), (33, 80), (36, 66), (36, 144), (48, 72), (48, 132), (66, 144), (68, 136), (72, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c211 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 80) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book211.force sym bad
end EFL13M33Three.Vacancy.G58

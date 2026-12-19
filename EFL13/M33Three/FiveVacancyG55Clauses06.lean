module
public import EFL13.M33Three.FiveVacancyG55Base

@[expose] public section
namespace EFL13M33Three.Vacancy.G55
open EFLOuter8 EFLMask
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private theorem book180 : clauseBook blocks 7 1483982408838627204363015126130370134412052063532798751330322070419013477150397702438384624504374693572062792083485012458892737827863859181249743952495833044275499006546673664 [(12, 96), (12, 144), (18, 68), (18, 129), (33, 80), (33, 136), (65, 130), (66, 160), (68, 129), (72, 132), (80, 136), (96, 144)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c180 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 18) (decode 8 129) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 65) (decode 8 130) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 129) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 144) := by
  simpa only [forces,or_false] using book180.force sym bad

private theorem book181 : clauseBook blocks 7 1483982408838627204363015126121004888761104086838653959480812818319620519203700770018823507121654517965732461053604287606018224944192671260793203084153152017338388007551500288 [(12, 96), (12, 144), (18, 68), (18, 160), (33, 66), (33, 136), (65, 130), (66, 136), (68, 160), (72, 132), (80, 129), (96, 144)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c181 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 65) (decode 8 130) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 144) := by
  simpa only [forces,or_false] using book181.force sym bad
end EFL13M33Three.Vacancy.G55

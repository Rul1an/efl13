module
public import EFL13.M33Three.FiveVacancyClause

@[expose] public section
namespace EFL13M33Three.Vacancy
open EFLOuter8
set_option maxRecDepth 8192

private theorem book42x0 : clauseBook [7, 25, 42, 52, 76, 82, 33, 65, 129, 130, 132, 136, 144, 96, 160, 192] 7 1483982408838627204363015126133491882962368100126896114737440452582261701724761735280319366143578422917939272371544019630589928345732224146271246960720258251754500161340964864 [(33, 132), (65, 130), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book42x1 : clauseBook [7, 25, 42, 52, 76, 82, 33, 65, 129, 130, 132, 136, 144, 96, 160, 192] 7 1483982408838627204363015126133491882962368100126894792628339816531204200397429760625450049528178235582974215234045747944113147507900668265509329925041672905933149872934879232 [(33, 132), (65, 136), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book42x2 : clauseBook [7, 25, 42, 52, 76, 82, 33, 65, 129, 130, 132, 136, 144, 96, 160, 192] 7 1483982408838627204363015126121004888761104142292049163360332960367663400145028788080881208406991942153271760517582252381972095663469409838848410326380821069133534089447473152 [(33, 132), (65, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book42x3 : clauseBook [7, 25, 42, 52, 76, 82, 33, 65, 129, 130, 132, 136, 144, 96, 160, 192] 7 1483982408838627204363015126133491882962368066854857802450417402895637105811278900250360183471959799986272910846271255404375554984679415668235629763493870116373700920286904320 [(33, 136), (65, 144), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book42x4 : clauseBook [7, 25, 42, 52, 76, 82, 33, 65, 129, 130, 132, 136, 144, 96, 160, 192] 7 1483982408838627204363015126121004888761104142292046519464282490927269659529958270629916761646523515758667138199730955882131555465599049035791914318153626791028890146871181312 [(33, 136), (65, 160), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem rows42 : CoversRows (sys [7, 25, 42, 52, 76, 82, 33, 65, 129, 130, 132, 136, 144, 96, 160, 192]) := by
  apply viaConflicts
  intro P sym rule bad
  have c0 := book42x0.force sym bad
  simp only [forces, or_false] at c0
  have c1 := book42x1.force sym bad
  simp only [forces, or_false] at c1
  have c2 := book42x2.force sym bad
  simp only [forces, or_false] at c2
  have c3 := book42x3.force sym bad
  simp only [forces, or_false] at c3
  have c4 := book42x4.force sym bad
  simp only [forces, or_false] at c4
  rcases c0 with h0_1 | h0_5 | h0_10
  · rcases c3 with h3_2 | h3_8 | h3_12
    · exact collides rule h0_1 h3_2 (by decide +kernel) (by decide +kernel)
    · rcases c4 with h4_2 | h4_9 | h4_12
      · exact collides rule h0_1 h4_2 (by decide +kernel) (by decide +kernel)
      · exact collides rule h3_8 h4_9 (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h0_1) (sym h4_12) (by decide +kernel) (by decide +kernel)
    · exact collides rule (sym h0_1) (sym h3_12) (by decide +kernel) (by decide +kernel)
  · rcases c1 with h1_1 | h1_7 | h1_11
    · rcases c3 with h3_2 | h3_8 | h3_12
      · exact collides rule h1_1 h3_2 (by decide +kernel) (by decide +kernel)
      · exact collides rule h0_5 h3_8 (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h1_1) (sym h3_12) (by decide +kernel) (by decide +kernel)
    · exact collides rule h0_5 h1_7 (by decide +kernel) (by decide +kernel)
    · exact collides rule (sym h0_5) (sym h1_11) (by decide +kernel) (by decide +kernel)
  · rcases c1 with h1_1 | h1_7 | h1_11
    · rcases c3 with h3_2 | h3_8 | h3_12
      · exact collides rule h1_1 h3_2 (by decide +kernel) (by decide +kernel)
      · rcases c4 with h4_2 | h4_9 | h4_12
        · exact collides rule h1_1 h4_2 (by decide +kernel) (by decide +kernel)
        · exact collides rule h3_8 h4_9 (by decide +kernel) (by decide +kernel)
        · exact collides rule h0_10 h4_12 (by decide +kernel) (by decide +kernel)
      · exact collides rule h0_10 h3_12 (by decide +kernel) (by decide +kernel)
    · rcases c3 with h3_2 | h3_8 | h3_12
      · exact collides rule (sym h1_7) (sym h3_2) (by decide +kernel) (by decide +kernel)
      · exact collides rule h1_7 h3_8 (by decide +kernel) (by decide +kernel)
      · exact collides rule h0_10 h3_12 (by decide +kernel) (by decide +kernel)
    · exact collides rule h0_10 h1_11 (by decide +kernel) (by decide +kernel)
end EFL13M33Three.Vacancy

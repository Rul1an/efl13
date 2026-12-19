module
public import EFL13.M33Three.FiveVacancyClause

@[expose] public section
namespace EFL13M33Three.Vacancy
open EFLOuter8
set_option maxRecDepth 8192

private theorem book46x0 : clauseBook [7, 25, 42, 76, 146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80] 7 709803444339961323596268012817560324345987798714018451988520599131820918816512319730450762764422901705490382687867401323638671015936 [(48, 65), (66, 136), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book46x1 : clauseBook [7, 25, 42, 76, 146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80] 7 709803444339960377948119299350059229649025395267287130074779874808165666893751526078470004746145964309679357644085579224036623253504 [(48, 129), (65, 136), (66, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book46x2 : clauseBook [7, 25, 42, 76, 146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80] 7 709803445001177737355748330088828032630046623337837419651112920562366378377941107791157403145829386400514181874409847893592394170368 [(48, 129), (66, 136), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book46x3 : clauseBook [7, 25, 42, 76, 146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80] 7 709803445000694511151755748195768642482258462058131921728699932324430660507631438259351761354891001839164273268990995407919271378944 [(48, 132), (66, 136), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book46x4 : clauseBook [7, 25, 42, 76, 146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80] 7 709803444339961323596268012817560324345987798714018451988522366841603991001613701405137003463828819808458096403359277978423918592000 [(65, 136), (66, 132), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem rows46 : CoversRows (sys [7, 25, 42, 76, 146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80]) := by
  apply viaConflicts
  intro P sym rule bad
  have c0 := book46x0.force sym bad
  simp only [forces, or_false] at c0
  have c1 := book46x1.force sym bad
  simp only [forces, or_false] at c1
  have c2 := book46x2.force sym bad
  simp only [forces, or_false] at c2
  have c3 := book46x3.force sym bad
  simp only [forces, or_false] at c3
  have c4 := book46x4.force sym bad
  simp only [forces, or_false] at c4
  rcases c0 with h0_14 | h0_23 | h0_25
  · rcases c1 with h1_16 | h1_20 | h1_22
    · exact collides rule h0_14 h1_16 (by decide +kernel) (by decide +kernel)
    · rcases c2 with h2_16 | h2_23 | h2_25
      · exact collides rule h0_14 h2_16 (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h1_20) (sym h2_23) (by decide +kernel) (by decide +kernel)
      · rcases c3 with h3_17 | h3_23 | h3_24
        · exact collides rule (sym h2_25) (sym h3_17) (by decide +kernel) (by decide +kernel)
        · exact collides rule (sym h1_20) (sym h3_23) (by decide +kernel) (by decide +kernel)
        · exact collides rule h2_25 h3_24 (by decide +kernel) (by decide +kernel)
    · rcases c2 with h2_16 | h2_23 | h2_25
      · exact collides rule h0_14 h2_16 (by decide +kernel) (by decide +kernel)
      · exact collides rule h1_22 h2_23 (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h1_22) (sym h2_25) (by decide +kernel) (by decide +kernel)
  · rcases c1 with h1_16 | h1_20 | h1_22
    · rcases c4 with h4_20 | h4_22 | h4_24
      · exact collides rule (sym h0_23) (sym h4_20) (by decide +kernel) (by decide +kernel)
      · exact collides rule h0_23 h4_22 (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h1_16) (sym h4_24) (by decide +kernel) (by decide +kernel)
    · exact collides rule (sym h0_23) (sym h1_20) (by decide +kernel) (by decide +kernel)
    · exact collides rule h0_23 h1_22 (by decide +kernel) (by decide +kernel)
  · rcases c3 with h3_17 | h3_23 | h3_24
    · exact collides rule (sym h0_25) (sym h3_17) (by decide +kernel) (by decide +kernel)
    · rcases c4 with h4_20 | h4_22 | h4_24
      · exact collides rule (sym h3_23) (sym h4_20) (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h0_25) (sym h4_22) (by decide +kernel) (by decide +kernel)
      · exact collides rule h0_25 h4_24 (by decide +kernel) (by decide +kernel)
    · exact collides rule h0_25 h3_24 (by decide +kernel) (by decide +kernel)
end EFL13M33Three.Vacancy

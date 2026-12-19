module
public import EFL13.M33Three.FiveVacancyClause

@[expose] public section
namespace EFL13M33Three.Vacancy
open EFLOuter8
set_option maxRecDepth 8192

private theorem book44x0 : clauseBook [7, 25, 42, 52, 76, 193, 33, 18, 66, 130, 132, 136, 80, 144, 96, 160] 7 18730491301896008841684788075949572470112702410532485125393911372577223548576361501109413862434252243424548045344132170872509689753772564554973184 [(33, 132), (66, 136), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book44x1 : clauseBook [7, 25, 42, 52, 76, 193, 33, 18, 66, 130, 132, 136, 80, 144, 96, 160] 7 18730491301896008841684127345283745378946570871800207421139758542632586684319373183748575391858980205318301179737913001137608806057992769845067776 [(33, 136), (80, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book44x2 : clauseBook [7, 25, 42, 52, 76, 193, 33, 18, 66, 130, 132, 136, 80, 144, 96, 160] 7 18730491301895964478971665636121153118715432243693083522305866148299241081521496508402050484067098396177092013527606689965487326113219154123161600 [(33, 144), (80, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book44x3 : clauseBook [7, 25, 42, 52, 76, 193, 33, 18, 66, 130, 132, 136, 80, 144, 96, 160] 7 18730491301896008841684788560121424611408062971017329875958637809397059704053613361124671162622108010375310467948744939344625396050854934948610048 [(66, 136), (80, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book44x4 : clauseBook [7, 25, 42, 52, 76, 193, 33, 18, 66, 130, 132, 136, 80, 144, 96, 160] 7 6243497100632051006839159292114568447867262718616357331389796688210766274350727285514501190244341493702659812267638876607590997003330394477559808 [(66, 160), (80, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem rows44 : CoversRows (sys [7, 25, 42, 52, 76, 193, 33, 18, 66, 130, 132, 136, 80, 144, 96, 160]) := by
  apply viaConflicts
  intro P sym rule bad
  have c0 := book44x0.force sym bad
  simp only [forces, or_false] at c0
  have c1 := book44x1.force sym bad
  simp only [forces, or_false] at c1
  have c2 := book44x2.force sym bad
  simp only [forces, or_false] at c2
  have c3 := book44x3.force sym bad
  simp only [forces, or_false] at c3
  have c4 := book44x4.force sym bad
  simp only [forces, or_false] at c4
  rcases c0 with h0_8 | h0_12 | h0_15
  · rcases c1 with h1_9 | h1_16 | h1_19
    · exact collides rule h0_8 h1_9 (by decide +kernel) (by decide +kernel)
    · rcases c3 with h3_12 | h3_15 | h3_20
      · rcases c4 with h4_14 | h4_15 | h4_20
        · exact collides rule h3_12 h4_14 (by decide +kernel) (by decide +kernel)
        · exact collides rule h1_16 h4_15 (by decide +kernel) (by decide +kernel)
        · exact collides rule (sym h0_8) (sym h4_20) (by decide +kernel) (by decide +kernel)
      · exact collides rule h1_16 h3_15 (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h0_8) (sym h3_20) (by decide +kernel) (by decide +kernel)
    · rcases c3 with h3_12 | h3_15 | h3_20
      · rcases c4 with h4_14 | h4_15 | h4_20
        · exact collides rule h3_12 h4_14 (by decide +kernel) (by decide +kernel)
        · exact collides rule (sym h1_19) (sym h4_15) (by decide +kernel) (by decide +kernel)
        · exact collides rule (sym h0_8) (sym h4_20) (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h1_19) (sym h3_15) (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h0_8) (sym h3_20) (by decide +kernel) (by decide +kernel)
  · rcases c4 with h4_14 | h4_15 | h4_20
    · exact collides rule h0_12 h4_14 (by decide +kernel) (by decide +kernel)
    · rcases c1 with h1_9 | h1_16 | h1_19
      · rcases c2 with h2_10 | h2_16 | h2_19
        · exact collides rule h1_9 h2_10 (by decide +kernel) (by decide +kernel)
        · exact collides rule h4_15 h2_16 (by decide +kernel) (by decide +kernel)
        · exact collides rule (sym h4_15) (sym h2_19) (by decide +kernel) (by decide +kernel)
      · exact collides rule h4_15 h1_16 (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h4_15) (sym h1_19) (by decide +kernel) (by decide +kernel)
    · rcases c1 with h1_9 | h1_16 | h1_19
      · rcases c2 with h2_10 | h2_16 | h2_19
        · exact collides rule h1_9 h2_10 (by decide +kernel) (by decide +kernel)
        · exact collides rule (sym h4_20) (sym h2_16) (by decide +kernel) (by decide +kernel)
        · exact collides rule h4_20 h2_19 (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h4_20) (sym h1_16) (by decide +kernel) (by decide +kernel)
      · exact collides rule h4_20 h1_19 (by decide +kernel) (by decide +kernel)
  · rcases c1 with h1_9 | h1_16 | h1_19
    · rcases c2 with h2_10 | h2_16 | h2_19
      · exact collides rule h1_9 h2_10 (by decide +kernel) (by decide +kernel)
      · exact collides rule h0_15 h2_16 (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h0_15) (sym h2_19) (by decide +kernel) (by decide +kernel)
    · exact collides rule h0_15 h1_16 (by decide +kernel) (by decide +kernel)
    · exact collides rule (sym h0_15) (sym h1_19) (by decide +kernel) (by decide +kernel)
end EFL13M33Three.Vacancy

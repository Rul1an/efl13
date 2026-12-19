module
public import EFL13.M33Three.FiveVacancyG59Clauses00
public import EFL13.M33Three.FiveVacancyG59Clauses02
public import EFL13.M33Three.FiveVacancyG59Clauses03
public import EFL13.M33Three.FiveVacancyG59Clauses04
public import EFL13.M33Three.FiveVacancyG59Clauses06
public import EFL13.M33Three.FiveVacancyG59Clauses07
public import EFL13.M33Three.FiveVacancyG59Node0081
public import EFL13.M33Three.FiveVacancyG59Node0082
public import EFL13.M33Three.FiveVacancyG59Node0083
public import EFL13.M33Three.FiveVacancyG59Node0084
public import EFL13.M33Three.FiveVacancyG59Node0085
public import EFL13.M33Three.FiveVacancyG59Node0086
public import EFL13.M33Three.FiveVacancyG59Node0087
public import EFL13.M33Three.FiveVacancyG59Node0088

@[expose] public section
namespace EFL13M33Three.Vacancy.G59
open EFLOuter8 EFLMask
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000
theorem stop89 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) (rule : Reject P)
    (h3_65 : P (decode 8 96) (decode 8 130)) : False := by
  rcases c137 sym bad with h137_5 | h137_7 | h137_15 | h137_17 | h137_27 | h137_35 | h137_44 | h137_46 | h137_50 | h137_57 | h137_60 | h137_66
  · exact stop81 sym bad rule h3_65 h137_5
  · exact stop82 sym bad rule h3_65 h137_7
  · exact collides rule h3_65 (sym h137_15) (by decide +kernel) (by decide +kernel)
  · exact stop83 sym bad rule h3_65 h137_17
  · exact stop84 sym bad rule h3_65 h137_27
  · exact stop85 sym bad rule h3_65 h137_35
  · exact stop86 sym bad rule h3_65 h137_44
  · exact collides rule (sym h3_65) (sym h137_46) (by decide +kernel) (by decide +kernel)
  · exact stop87 sym bad rule h3_65 h137_50
  · exact collides rule (sym h3_65) (sym h137_57) (by decide +kernel) (by decide +kernel)
  · exact stop88 sym bad rule h3_65 h137_60
  · exact collides rule h3_65 h137_66 (by decide +kernel) (by decide +kernel)
end EFL13M33Three.Vacancy.G59

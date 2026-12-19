module
public import EFL13.M33Three.FiveVacancyG59Clauses00
public import EFL13.M33Three.FiveVacancyG59Clauses01
public import EFL13.M33Three.FiveVacancyG59Clauses03
public import EFL13.M33Three.FiveVacancyG59Clauses04
public import EFL13.M33Three.FiveVacancyG59Clauses07
public import EFL13.M33Three.FiveVacancyG59Node0018
public import EFL13.M33Three.FiveVacancyG59Node0028
public import EFL13.M33Three.FiveVacancyG59Node0035
public import EFL13.M33Three.FiveVacancyG59Node0042
public import EFL13.M33Three.FiveVacancyG59Node0048
public import EFL13.M33Three.FiveVacancyG59Node0055
public import EFL13.M33Three.FiveVacancyG59Node0062
public import EFL13.M33Three.FiveVacancyG59Node0071
public import EFL13.M33Three.FiveVacancyG59Node0073
public import EFL13.M33Three.FiveVacancyG59Node0080
public import EFL13.M33Three.FiveVacancyG59Node0089

@[expose] public section
namespace EFL13M33Three.Vacancy.G59
open EFLOuter8 EFLMask
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000
theorem stop90 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) (rule : Reject P) : False := by
  rcases c3 sym bad with h3_2 | h3_11 | h3_20 | h3_26 | h3_36 | h3_41 | h3_49 | h3_55 | h3_58 | h3_60 | h3_65
  · exact stop18 sym bad rule h3_2
  · exact stop28 sym bad rule h3_11
  · exact stop35 sym bad rule h3_20
  · exact stop42 sym bad rule h3_26
  · exact stop48 sym bad rule h3_36
  · exact stop55 sym bad rule h3_41
  · exact stop62 sym bad rule h3_49
  · exact stop71 sym bad rule h3_55
  · exact stop73 sym bad rule h3_58
  · exact stop80 sym bad rule h3_60
  · exact stop89 sym bad rule h3_65
end EFL13M33Three.Vacancy.G59

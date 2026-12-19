module
public import EFL13.M33Three.FiveVacancyClause

@[expose] public section
namespace EFL13M33Three.Vacancy
open EFLOuter8
set_option maxRecDepth 8192

private theorem book43x0 : clauseBook [7, 25, 42, 52, 76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192] 7 1483982408838627204363015126133491882962368765567623365270625665394990961871057578980413317220770570746603805469404695850273807406939295529270672668439713458268851539621707776 [(33, 66), (80, 129), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book43x1 : clauseBook [7, 25, 42, 52, 76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192] 7 1483982408838627204363015126133491882962370185174506754805052534782189669422923841935819425347643833924962446922125907572867385615382005384349600430037904086819758613687435264 [(33, 80), (65, 132), (66, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book43x2 : clauseBook [7, 25, 42, 52, 76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192] 7 1483982408838627204363015126133491882962368765567623365270625665394990961871057578980413317220770570743070111339848730660129341900591229818944242376928086770101549093737201664 [(33, 80), (66, 129), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book43x3 : clauseBook [7, 25, 42, 52, 76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192] 7 1483982408838627204363015126133491882962368765567623365109550264064130330851260863051026223985604596605407365361276107223572831298710632839482721926958513851552190912201228288 [(33, 80), (66, 132), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book43x4 : clauseBook [7, 25, 42, 52, 76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192] 7 18730491301898792602059668535355422902756165304831954884512946787214191356294957487073010852834095421631888131971579636440587702714038225633017856 [(33, 192), (65, 132), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem rows43 : CoversRows (sys [7, 25, 42, 52, 76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192]) := by
  apply viaConflicts
  intro P sym rule bad
  have c0 := book43x0.force sym bad
  simp only [forces, or_false] at c0
  have c1 := book43x1.force sym bad
  simp only [forces, or_false] at c1
  have c2 := book43x2.force sym bad
  simp only [forces, or_false] at c2
  have c3 := book43x3.force sym bad
  simp only [forces, or_false] at c3
  have c4 := book43x4.force sym bad
  simp only [forces, or_false] at c4
  rcases c0 with h0_0 | h0_12 | h0_17
  · rcases c1 with h1_1 | h1_5 | h1_8
    · exact collides rule h0_0 h1_1 (by decide +kernel) (by decide +kernel)
    · rcases c2 with h2_1 | h2_8 | h2_17
      · exact collides rule h0_0 h2_1 (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h0_0) h2_8 (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h1_5) (sym h2_17) (by decide +kernel) (by decide +kernel)
    · exact collides rule (sym h0_0) h1_8 (by decide +kernel) (by decide +kernel)
  · rcases c1 with h1_1 | h1_5 | h1_8
    · exact collides rule h0_12 (sym h1_1) (by decide +kernel) (by decide +kernel)
    · rcases c2 with h2_1 | h2_8 | h2_17
      · exact collides rule h0_12 (sym h2_1) (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h0_12) (sym h2_8) (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h1_5) (sym h2_17) (by decide +kernel) (by decide +kernel)
    · exact collides rule (sym h0_12) (sym h1_8) (by decide +kernel) (by decide +kernel)
  · rcases c3 with h3_1 | h3_9 | h3_16
    · rcases c4 with h4_4 | h4_5 | h4_12
      · exact collides rule h3_1 h4_4 (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h0_17) (sym h4_5) (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h3_1) h4_12 (by decide +kernel) (by decide +kernel)
    · exact collides rule (sym h0_17) (sym h3_9) (by decide +kernel) (by decide +kernel)
    · exact collides rule h0_17 h3_16 (by decide +kernel) (by decide +kernel)
end EFL13M33Three.Vacancy

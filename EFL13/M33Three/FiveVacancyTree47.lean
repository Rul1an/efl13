module
public import EFL13.M33Three.FiveVacancyClause

@[expose] public section
namespace EFL13M33Three.Vacancy
open EFLOuter8
set_option maxRecDepth 8192

private theorem book47x0 : clauseBook [7, 25, 42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 7 4149515568880992958512407863691199511058632515155020479777522968090724195379259844265574846888792329797453698410690179819389656227757868013130965211418865279651758121706111887212544 [(12, 18), (48, 130), (66, 144)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book47x1 : clauseBook [7, 25, 42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 7 4149515568880992958512407863691199511058632515155020479777522968090724195379259844265574846888792329797424750388380850770533763481505695991566157318191842680870571313122557453926400 [(12, 48), (33, 130), (66, 144)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book47x2 : clauseBook [7, 25, 42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 7 4149515568880992958512407863691199511058632515155042661135075941544353913258161330296313396010671366024060225826944381299895847633737047570324058043727482670303415323663715541188608 [(12, 48), (66, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book47x3 : clauseBook [7, 25, 42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 7 4149515568880992958512407863691225084422756703763335595106923499725699484554830765275290739706450159692002478386035704595044900060915772420050772984374478728339709357765720885166080 [(12, 144), (33, 130), (48, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book47x4 : clauseBook [7, 25, 42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 7 4149515568880992958512407863691225084422756703763335595106923509812613070831817443618725005343215293792415731625190051589808011547820545923336689506426639978840334472399529242001408 [(12, 144), (48, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book47x5 : clauseBook [7, 25, 42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 7 4149515568880992958512407863691225084422756703763335595106923503193076029837544935955846268519088174539019534186995011374494719634539288311805306788829909158174506816886026870456320 [(12, 144), (48, 130), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book47x6 : clauseBook [7, 25, 42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 7 4149515568880992958512407863691237871104818798067548606165506190193604011061928680457373916085989409556696721726493658703288254013061357569535822757171637322061666709852523459510272 [(18, 33), (48, 66), (65, 144), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book47x7 : clauseBook [7, 25, 42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] 7 4149515568880992958512407863691237871104818798067559696844282666203073184582081077732844283408363295924713453504597315747990342739699879717045353518168631542627863438733717087977472 [(33, 130), (48, 66), (65, 144), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem rows47 : CoversRows (sys [7, 25, 42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96]) := by
  apply viaConflicts
  intro P sym rule bad
  have c0 := book47x0.force sym bad
  simp only [forces, or_false] at c0
  have c1 := book47x1.force sym bad
  simp only [forces, or_false] at c1
  have c2 := book47x2.force sym bad
  simp only [forces, or_false] at c2
  have c3 := book47x3.force sym bad
  simp only [forces, or_false] at c3
  have c4 := book47x4.force sym bad
  simp only [forces, or_false] at c4
  have c5 := book47x5.force sym bad
  simp only [forces, or_false] at c5
  have c6 := book47x6.force sym bad
  simp only [forces, or_false] at c6
  have c7 := book47x7.force sym bad
  simp only [forces, or_false] at c7
  rcases c0 with h0_0 | h0_19 | h0_23
  · rcases c1 with h1_2 | h1_14 | h1_23
    · exact collides rule h0_0 h1_2 (by decide +kernel) (by decide +kernel)
    · rcases c2 with h2_2 | h2_22 | h2_25
      · exact collides rule h0_0 h2_2 (by decide +kernel) (by decide +kernel)
      · rcases c5 with h5_8 | h5_19 | h5_24
        · exact collides rule h0_0 h5_8 (by decide +kernel) (by decide +kernel)
        · exact collides rule (sym h1_14) (sym h5_19) (by decide +kernel) (by decide +kernel)
        · exact collides rule (sym h2_22) (sym h5_24) (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h1_14) (sym h2_25) (by decide +kernel) (by decide +kernel)
    · rcases c2 with h2_2 | h2_22 | h2_25
      · exact collides rule h0_0 h2_2 (by decide +kernel) (by decide +kernel)
      · exact collides rule h1_23 h2_22 (by decide +kernel) (by decide +kernel)
      · rcases c5 with h5_8 | h5_19 | h5_24
        · exact collides rule h0_0 h5_8 (by decide +kernel) (by decide +kernel)
        · exact collides rule (sym h2_25) (sym h5_19) (by decide +kernel) (by decide +kernel)
        · exact collides rule h2_25 h5_24 (by decide +kernel) (by decide +kernel)
  · rcases c3 with h3_8 | h3_14 | h3_18
    · rcases c1 with h1_2 | h1_14 | h1_23
      · exact collides rule h3_8 h1_2 (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h0_19) (sym h1_14) (by decide +kernel) (by decide +kernel)
      · rcases c2 with h2_2 | h2_22 | h2_25
        · exact collides rule h3_8 h2_2 (by decide +kernel) (by decide +kernel)
        · exact collides rule h1_23 h2_22 (by decide +kernel) (by decide +kernel)
        · exact collides rule (sym h0_19) (sym h2_25) (by decide +kernel) (by decide +kernel)
    · exact collides rule (sym h0_19) (sym h3_14) (by decide +kernel) (by decide +kernel)
    · exact collides rule h0_19 h3_18 (by decide +kernel) (by decide +kernel)
  · rcases c2 with h2_2 | h2_22 | h2_25
    · rcases c3 with h3_8 | h3_14 | h3_18
      · exact collides rule h2_2 h3_8 (by decide +kernel) (by decide +kernel)
      · rcases c4 with h4_8 | h4_18 | h4_25
        · exact collides rule h2_2 h4_8 (by decide +kernel) (by decide +kernel)
        · rcases c5 with h5_8 | h5_19 | h5_24
          · exact collides rule h2_2 h5_8 (by decide +kernel) (by decide +kernel)
          · exact collides rule (sym h3_14) (sym h5_19) (by decide +kernel) (by decide +kernel)
          · exact collides rule (sym h4_18) (sym h5_24) (by decide +kernel) (by decide +kernel)
        · exact collides rule (sym h3_14) (sym h4_25) (by decide +kernel) (by decide +kernel)
      · rcases c5 with h5_8 | h5_19 | h5_24
        · exact collides rule h2_2 h5_8 (by decide +kernel) (by decide +kernel)
        · exact collides rule h3_18 h5_19 (by decide +kernel) (by decide +kernel)
        · exact collides rule (sym h3_18) (sym h5_24) (by decide +kernel) (by decide +kernel)
    · exact collides rule h0_23 h2_22 (by decide +kernel) (by decide +kernel)
    · rcases c7 with h7_14 | h7_17 | h7_21 | h7_24
      · exact collides rule (sym h2_25) (sym h7_14) (by decide +kernel) (by decide +kernel)
      · exact collides rule h0_23 (sym h7_17) (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h0_23) (sym h7_21) (by decide +kernel) (by decide +kernel)
      · exact collides rule h2_25 h7_24 (by decide +kernel) (by decide +kernel)
end EFL13M33Three.Vacancy

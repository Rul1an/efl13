module
public import EFL13.M33Three.FiveVacancyClause

@[expose] public section
namespace EFL13M33Three.Vacancy
open EFLOuter8
set_option maxRecDepth 8192

private theorem book45x0 : clauseBook [7, 25, 42, 76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192] 7 1483982408838627204363015126133491882962368765567622704053896689865102535329587248145237105161013611020536407669491804962482590593721255036789941743498399721795828679941554176 [(20, 33), (65, 132), (66, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book45x1 : clauseBook [7, 25, 42, 76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192] 7 1483982408838627204363015126133491882962368765567622043159318516996935370267774163624385518901937258791143592572612740340481830658428004852214703529160516721906770465163051008 [(20, 33), (65, 136), (66, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book45x2 : clauseBook [7, 25, 42, 76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192] 7 1483982408838627204363015126133491882962369475371064398821110124558701889105520379622940159224450242611482575460630292985223846264224421489397470464886860547833337412965105664 [(20, 65), (33, 132), (66, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book45x3 : clauseBook [7, 25, 42, 76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192] 7 1483982408838627204363015126133491882962369475371063077193029180153228189861706880124511316781623369754831923862840838830707813008454763850250671067193099797026217519434694656 [(20, 66), (33, 136), (36, 65)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book45x4 : clauseBook [7, 25, 42, 76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192] 7 1483982408838627204363015126133491882962368765567622043159318516996935370267774163624385518901937258791141867136024887712815660820201889810598045693675945390571408270452326400 [(20, 66), (36, 136), (65, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

private theorem book45x5 : clauseBook [7, 25, 42, 76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192] 7 1483982408838627204363015126130370134412052773336241107307014511502364674552598238847850842156285666316067198357762380709398349737329986919733274155881180508254807341228097536 [(20, 129), (65, 136), (66, 160)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem rows45 : CoversRows (sys [7, 25, 42, 76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192]) := by
  apply viaConflicts
  intro P sym rule bad
  have c0 := book45x0.force sym bad
  simp only [forces, or_false] at c0
  have c1 := book45x1.force sym bad
  simp only [forces, or_false] at c1
  have c2 := book45x2.force sym bad
  simp only [forces, or_false] at c2
  have c3 := book45x3.force sym bad
  simp only [forces, or_false] at c3
  have c4 := book45x4.force sym bad
  simp only [forces, or_false] at c4
  have c5 := book45x5.force sym bad
  simp only [forces, or_false] at c5
  rcases c0 with h0_0 | h0_16 | h0_21
  · rcases c2 with h2_1 | h2_8 | h2_21
    · exact collides rule h0_0 h2_1 (by decide +kernel) (by decide +kernel)
    · exact collides rule (sym h0_0) h2_8 (by decide +kernel) (by decide +kernel)
    · rcases c5 with h5_3 | h5_17 | h5_22
      · exact collides rule h0_0 h5_3 (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h2_21) (sym h5_17) (by decide +kernel) (by decide +kernel)
      · exact collides rule h2_21 h5_22 (by decide +kernel) (by decide +kernel)
  · rcases c1 with h1_0 | h1_17 | h1_20
    · rcases c2 with h2_1 | h2_8 | h2_21
      · exact collides rule h0_16 (sym h2_1) (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h0_16) (sym h2_8) (by decide +kernel) (by decide +kernel)
      · rcases c5 with h5_3 | h5_17 | h5_22
        · exact collides rule h1_0 h5_3 (by decide +kernel) (by decide +kernel)
        · exact collides rule h0_16 h5_17 (by decide +kernel) (by decide +kernel)
        · exact collides rule h2_21 h5_22 (by decide +kernel) (by decide +kernel)
    · exact collides rule h0_16 h1_17 (by decide +kernel) (by decide +kernel)
    · exact collides rule (sym h0_16) (sym h1_20) (by decide +kernel) (by decide +kernel)
  · rcases c1 with h1_0 | h1_17 | h1_20
    · rcases c5 with h5_3 | h5_17 | h5_22
      · exact collides rule h1_0 h5_3 (by decide +kernel) (by decide +kernel)
      · exact collides rule (sym h0_21) (sym h5_17) (by decide +kernel) (by decide +kernel)
      · exact collides rule h0_21 h5_22 (by decide +kernel) (by decide +kernel)
    · exact collides rule (sym h0_21) (sym h1_17) (by decide +kernel) (by decide +kernel)
    · exact collides rule h0_21 h1_20 (by decide +kernel) (by decide +kernel)
end EFL13M33Three.Vacancy

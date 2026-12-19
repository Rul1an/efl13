module
public import EFL13.M33Three.FiveVacancyG59Base

@[expose] public section
namespace EFL13M33Three.Vacancy.G59
open EFLOuter8 EFLMask
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private theorem book0 : clauseBook blocks 7 1013065324433836171511818326096487377378099269920761260328499872767795467801658814634001203812201950863134899277436163561794608192863240606782789776508458406633903255629571555328 [(12, 48), (12, 65), (18, 33), (20, 136), (36, 72), (36, 144), (48, 65), (66, 160), (72, 144), (80, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c0 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 65) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book0.force sym bad

private theorem book1 : clauseBook blocks 7 1013065324433836171511818326096487377378099269920761260328499872767795467801658814634001203812201950863134899277436162155723819466246749507565958977991181275264147421600164085760 [(12, 48), (12, 66), (18, 33), (20, 136), (36, 72), (36, 144), (48, 66), (65, 160), (72, 144), (80, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c1 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 66) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 65) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book1.force sym bad

private theorem book2 : clauseBook blocks 7 1013065324433836171511818326096481133880998637947389176571579514663746226293861127538216273628190649384616863659384269863823933989170023521560100221964044407768626515616901103616 [(12, 48), (12, 66), (18, 33), (20, 160), (36, 80), (36, 136), (48, 66), (65, 144), (72, 129), (80, 136), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c2 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 66) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book2.force sym bad

private theorem book3 : clauseBook blocks 7 1013065324433836171511818326096487377378099269920761260328499872767795467801658814634001203812201950863134899277436163662228235959050132828155420547831121064271590367054123761664 [(12, 48), (18, 33), (20, 65), (20, 136), (36, 72), (36, 144), (65, 136), (66, 160), (72, 144), (80, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c3 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book3.force sym bad

private theorem book4 : clauseBook blocks 7 1013065324433836171511818326096481133880998637936298498456152224015681168509204100757241565155092066048219698315493513598833691447730504824671598614015899939060519566444551208960 [(12, 48), (18, 33), (20, 65), (20, 160), (36, 72), (36, 144), (65, 160), (66, 136), (72, 144), (80, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c4 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 65) (decode 8 160) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book4.force sym bad

private theorem book5 : clauseBook blocks 7 1013065324433836171511818326096481133880998637947389176571579514663746226293861127538216273628190649384620397353197891314198659399974584706901591440032616168733216273195054661632 [(12, 48), (18, 33), (20, 72), (20, 160), (36, 65), (36, 136), (65, 136), (66, 144), (72, 160), (80, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c5 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 36) (decode 8 65) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book5.force sym bad

private theorem book6 : clauseBook blocks 7 1013065324433836171511818326096481133880998637936298498456152224015681168509204100757241565155092066048219698315388201005864250962471910132870035867729016870746909120916583612416 [(12, 48), (18, 33), (20, 72), (20, 160), (36, 66), (36, 144), (65, 136), (66, 144), (72, 160), (80, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c6 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book6.force sym bad

private theorem book7 : clauseBook blocks 7 1013065324433836171511818326096490499126649585924083321363267948514514758620788027754706445663045257946944263164100921736149174676372146335044206596358854151457656448055743873024 [(12, 48), (18, 33), (20, 96), (20, 129), (36, 80), (36, 136), (65, 144), (66, 160), (72, 130), (80, 136), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c7 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book7.force sym bad

private theorem book8 : clauseBook blocks 7 1013065324433836171511818326096490499126649585924083321363259122465126766257444477249724013493552920085347678904047301318426623634695330959867249800717759930354115763385915146240 [(12, 48), (18, 33), (20, 96), (20, 130), (36, 80), (36, 136), (65, 144), (66, 160), (72, 129), (80, 136), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c8 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 130) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book8.force sym bad

private theorem book9 : clauseBook blocks 7 1013065324433836171511818326096490499126649585924083320702212294940315730824706417954256206983551015620582508143903868326073695738243447160036358625507549953864288360897252950016 [(12, 48), (18, 33), (20, 96), (20, 136), (36, 72), (36, 129), (65, 144), (66, 160), (72, 129), (80, 130), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c9 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 129) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book9.force sym bad

private theorem book10 : clauseBook blocks 7 1013065324433836171511818326096481133880998637903026461465646476910491599347571788283233280422177584181892724063363950238658207782054745080157206155982928949767319050240663748608 [(12, 65), (12, 144), (18, 33), (20, 72), (20, 160), (36, 136), (48, 66), (65, 144), (72, 160), (80, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c10 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 65) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book10.force sym bad

private theorem book11 : clauseBook blocks 7 1013065324433836171511818326096490499126649585879720605596275159378416678852579001679102798841702222124970706447616460577802388682165925712872212055566492606584590996635478130688 [(12, 65), (12, 144), (18, 33), (20, 96), (20, 136), (36, 72), (48, 130), (65, 144), (66, 160), (80, 129), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c11 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 65) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book11.force sym bad

private theorem book12 : clauseBook blocks 7 1013065324433836171511818326096481133880998637903026462126702445700740198299487096316004320250582267146173943348118056398661767478447517833813256229499831685831460626574602141696 [(12, 66), (12, 144), (18, 33), (20, 160), (36, 72), (48, 65), (48, 136), (65, 136), (66, 144), (80, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c12 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 66) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book12.force sym bad

private theorem book13 : clauseBook blocks 7 1013065324433836171511818326096481133880998637958479855348062458886010311874599764119641220780783475047384618258164099267247459211951366454360276887788807164446343039670806380544 [(12, 66), (18, 33), (20, 160), (36, 80), (36, 136), (48, 72), (48, 129), (65, 144), (72, 129), (80, 136), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c13 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 66) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book13.force sym bad

private theorem book14 : clauseBook blocks 7 1013065324433836171511818326096481133880998637958479855348061198021812027251264971190358016185141712495722662822465766792470703341946889274667980656102836321673367969255452049408 [(12, 80), (12, 129), (18, 33), (20, 72), (20, 160), (36, 136), (48, 66), (65, 144), (72, 160), (80, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c14 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 129) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book14.force sym bad

private theorem book15 : clauseBook blocks 7 1013065324433836171511818326096474890383898005974017092153602872553398814678314434177339502466864224303901678185729525360074696009964324140089009117130944730320300250276705599488 [(12, 80), (12, 160), (18, 33), (20, 65), (36, 136), (48, 72), (48, 129), (66, 144), (72, 129), (80, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c15 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book15.force sym bad

private theorem book16 : clauseBook blocks 7 1013065324433836171511818326096474890383898005974017091492546903763150215726399126144568462638459541339620458900975416739447256041992691963058716921399510729730355399615064309760 [(12, 80), (12, 160), (18, 33), (20, 66), (20, 136), (36, 72), (48, 129), (65, 144), (66, 136), (80, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c16 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book16.force sym bad

private theorem book17 : clauseBook blocks 7 1013065324433836171511818326096474890383898005974017092153602872553398814678314434177339502466864224303901678185729524305521604465001955815931597793433690672722116535892733591552 [(12, 80), (12, 160), (18, 33), (20, 66), (36, 136), (48, 72), (48, 129), (65, 144), (72, 129), (80, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c17 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book17.force sym bad

private theorem book18 : clauseBook blocks 7 1013065324433836171511818326096474890383898005974017092153602242121299672366647037712697900169043343028073350738372213352959044289552913576175520471117123584372262298732684378112 [(12, 80), (12, 160), (18, 33), (20, 72), (20, 129), (36, 136), (48, 66), (65, 144), (72, 129), (80, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c18 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book18.force sym bad

private theorem book19 : clauseBook blocks 7 1013065324433836171511818326096474890383898005974017092153602872553398814678314434177339502466864224303901678185518900123919001156353688646054780014086551112471766759082320461824 [(12, 80), (12, 160), (18, 33), (20, 72), (36, 66), (36, 136), (48, 129), (65, 144), (66, 136), (80, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c19 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book19.force sym bad

private theorem book20 : clauseBook blocks 7 1013065324433836171511818326096474890383898005974017092814651906590556848201888381099052917019239213234071295551554136900420156210380819847666904628231626732124149674406108463104 [(12, 80), (12, 160), (18, 33), (20, 72), (36, 130), (48, 66), (48, 136), (65, 144), (66, 136), (80, 160), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c20 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book20.force sym bad

private theorem book21 : clauseBook blocks 7 1013065324433836171511818326096474890383898005974017092153602872553398814678314434177339502466864224303901678185518900525653512221101257531545303099377201743022515204780529287168 [(12, 80), (12, 160), (18, 33), (20, 72), (36, 136), (48, 66), (48, 129), (65, 144), (66, 129), (80, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c21 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 129) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book21.force sym bad

private theorem book22 : clauseBook blocks 7 1013065324433836171511818326096474890383898005974017091492542490738456219544727350892077244564420426769675598149735551220042802744171004054620903143970391849956197197736304443392 [(12, 80), (12, 160), (18, 33), (20, 96), (20, 136), (36, 66), (48, 130), (65, 144), (72, 129), (80, 160), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c22 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book22.force sym bad

private theorem book23 : clauseBook blocks 7 1013065324433836171511818326096474890383898005974017091492539969010059650298057765033510835373136901666362288361148802930999442082725197118632295716220729845905934019243133632512 [(12, 80), (12, 160), (18, 33), (20, 96), (20, 136), (36, 130), (48, 66), (65, 144), (72, 129), (80, 160), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c23 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book23.force sym bad

private theorem book24 : clauseBook blocks 7 1013065324433836171511818326096481133880998637958479855348062458886010311874599764119641220780783475047379317716969764917727731448944275469793840606679481568673475112463346171904 [(12, 80), (18, 33), (20, 66), (20, 160), (36, 136), (48, 72), (48, 129), (65, 144), (66, 160), (72, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c24 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book24.force sym bad

private theorem book25 : clauseBook blocks 7 1013065324433836171511818326096481133880998637958479856009111492923168345398173711041354635333158463977548935082794377512626283194323139501529147441477417628075508250976721043456 [(12, 80), (18, 33), (20, 72), (20, 160), (36, 130), (48, 66), (48, 136), (65, 144), (66, 136), (72, 160), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c25 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book25.force sym bad

private theorem book26 : clauseBook blocks 7 1013065324433836171511818326096481133880998637958479855348062458886010311874599764119641220780783475047379317716759141137859639205043577185407545912622992638973873781351141867520 [(12, 80), (18, 33), (20, 72), (20, 160), (36, 136), (48, 66), (48, 129), (65, 144), (66, 129), (72, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c26 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 129) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book26.force sym bad

private theorem book27 : clauseBook blocks 7 1013065324433836171511818326096493620875199901927405381736971544637647029280492080569979018654194930481934789003574260398683182369221083844173026760316507771737151501498385956864 [(12, 80), (18, 33), (20, 96), (20, 130), (36, 136), (48, 72), (48, 129), (65, 144), (66, 160), (72, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c27 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 130) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book27.force sym bad

private theorem book28 : clauseBook blocks 7 1013065324433836171511818326096493620875199901927405381075920304088141997666082246022019996059446857086366025572420306627817343432824399656573515600232914018622287160579553492992 [(12, 80), (18, 33), (20, 96), (20, 136), (36, 72), (36, 129), (48, 130), (65, 144), (66, 160), (72, 129), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c28 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 129) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book28.force sym bad

private theorem book29 : clauseBook blocks 7 1013065324433836171511818326096481133880998637958479855348062458886010311874599764119641220780783475047379317716969765319462242513691844355284363691970132199224223558161554997248 [(12, 80), (18, 33), (20, 160), (36, 66), (36, 136), (48, 72), (48, 129), (65, 144), (66, 136), (72, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c29 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book29.force sym bad
end EFL13M33Three.Vacancy.G59

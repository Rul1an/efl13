module
public import EFL13.M33Three.FiveVacancyG59Base

@[expose] public section
namespace EFL13M33Three.Vacancy.G59
open EFLOuter8 EFLMask
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private theorem book242 : clauseBook blocks 7 4052261297735344686047273304385902683284142339666486170054528204625064014178148263823094008748348781259721961933171310346853609956916856997929055025654303895081161211435202641920 [(12, 33), (12, 66), (12, 144), (18, 72), (18, 160), (20, 96), (33, 66), (33, 144), (36, 130), (65, 136), (66, 144), (72, 160), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c242 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 66) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book242.force sym bad

private theorem book243 : clauseBook blocks 7 4052261297735344686047273304385902683284142339666486168732423517013706952858492707100930357505772495642326557086816528734346806303933829046481974886750561785159355571788459278336 [(12, 33), (12, 66), (12, 144), (18, 160), (20, 65), (33, 66), (33, 144), (36, 80), (36, 136), (66, 144), (72, 129), (80, 136), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c243 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 66) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book243.force sym bad

private theorem book244 : clauseBook blocks 7 4052261297735344686047273304385905805032692655714170944212068346507382700516162253211526751087990507916885102793208523392714015980513619347280882031699253217117529710838402777088 [(12, 33), (12, 66), (18, 96), (18, 129), (20, 72), (20, 160), (33, 66), (36, 80), (36, 136), (65, 144), (72, 160), (80, 136), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c244 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 66) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 129) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book244.force sym bad

private theorem book245 : clauseBook blocks 7 4052261297735344686047273304385918292026893919683096470600972704018275850584549096177052534214361535831656028461824459171376872966753593030875178962277357004928377328719712223232 [(12, 33), (12, 80), (12, 130), (18, 72), (20, 96), (20, 129), (33, 80), (33, 130), (36, 136), (65, 144), (66, 160), (80, 130), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c245 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 130) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book245.force sym bad

private theorem book246 : clauseBook blocks 7 4052261297735344686047273304385918292026893919683096470600972704018275850584549096177052533717038299421869386306547523316224590052995360261211131954132275207169429427440647667712 [(12, 33), (12, 80), (12, 130), (18, 96), (20, 72), (20, 129), (33, 80), (33, 130), (36, 136), (65, 144), (66, 160), (72, 129), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c246 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 130) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book246.force sym bad

private theorem book247 : clauseBook blocks 7 4052261297735344686047273304385905805032692655714170944212068346507382700516162253211526751087990507916879802252014189444928799282254097248204968835880578251895410229329151393792 [(12, 33), (12, 80), (18, 96), (18, 129), (20, 72), (20, 160), (33, 80), (36, 66), (36, 136), (65, 144), (66, 136), (72, 160), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c247 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 80) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 129) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book247.force sym bad

private theorem book248 : clauseBook blocks 7 1013065324433836171511818326096493620875199901927405381736975957662341025462163855822470234738941099412733081133601069402340924695816784875289935901631277690522561805990322241536 [(12, 33), (12, 80), (20, 96), (20, 129), (33, 80), (36, 66), (36, 136), (48, 72), (48, 130), (65, 144), (66, 136), (72, 130), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c248 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 80) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book248.force sym bad

private theorem book249 : clauseBook blocks 7 1013065324433836171511818326096490499126649585946264679577282870996200963305839247839269754520605898202644089186396169372671934265827266309181583678404228714351713219183502163968 [(12, 33), (12, 80), (20, 96), (20, 129), (33, 80), (36, 72), (36, 130), (48, 65), (48, 136), (65, 136), (66, 160), (72, 130), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c249 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 80) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book249.force sym bad

private theorem book250 : clauseBook blocks 7 4052261297735344686047273304385902683284142339721939562614823738186747107593835771321298238429563408972967230174918192793850305399400022651767054380853506621924345705897058631680 [(12, 33), (12, 130), (18, 72), (18, 160), (20, 96), (20, 129), (33, 130), (36, 80), (36, 136), (65, 144), (72, 160), (80, 136), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c250 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 130) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book250.force sym bad

private theorem book251 : clauseBook blocks 7 4052261297735344686047273304385915170278343603668683730789720107969044618405512755313318336979757017846581947970282275732184600632293355703887028854040664914815094511004077260800 [(12, 33), (12, 130), (18, 96), (18, 129), (20, 65), (20, 136), (33, 130), (36, 72), (36, 144), (65, 136), (66, 160), (72, 144), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c251 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 130) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 129) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book251.force sym bad

private theorem book252 : clauseBook blocks 7 4052261297735344686047273304385905805032692655714170944212053216137003285036144738060128295940289357297005244061688033658453852011838777731349237465201281192815950639879377911808 [(12, 33), (12, 130), (18, 96), (18, 129), (20, 72), (20, 160), (33, 130), (36, 80), (36, 136), (65, 144), (72, 160), (80, 136), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c252 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 130) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 129) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book252.force sym bad

private theorem book253 : clauseBook blocks 7 1013065324433836171511818326096481133880998637903026461465646161694442028191738090050912479273267143543978560340001230934347204891115732493721763391888866788216114784703355027456 [(12, 33), (12, 144), (20, 65), (20, 160), (33, 144), (36, 66), (36, 136), (48, 72), (48, 129), (65, 160), (66, 136), (72, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c253 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 65) (decode 8 160) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book253.force sym bad

private theorem book254 : clauseBook blocks 7 1013065324433836171511818326096490499126649585946264678916229423934348933600593525665065123883484740341681480231633770032834066302535569442976601297020916554257032817315659382784 [(12, 48), (12, 65), (20, 96), (20, 129), (33, 80), (33, 136), (36, 72), (36, 130), (48, 65), (66, 160), (72, 130), (80, 136), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c254 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 65) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book254.force sym bad

private theorem book255 : clauseBook blocks 7 4052261297735344686047273304385905805032692655658717549007533807414325795812795998430839909432072179775566542611297745307662118729616065090125225153061078432440176363640916541440 [(12, 65), (12, 144), (18, 33), (18, 136), (20, 66), (20, 160), (33, 136), (36, 72), (36, 130), (65, 144), (66, 160), (72, 130), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c255 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 65) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book255.force sym bad

private theorem book256 : clauseBook blocks 7 5065326622169180857559091630482393182410791925546206773006568456280751306768886595239884606572597139971196232827395814556101316562146512961360273651387244513277757214063706767360 [(12, 65), (12, 144), (18, 96), (18, 129), (33, 80), (33, 136), (36, 72), (36, 130), (65, 144), (66, 160), (72, 130), (80, 136), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c256 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 65) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 129) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book256.force sym bad

private theorem book257 : clauseBook blocks 7 1013065324433836171511818326096474890383898005951835735922742617368376418303993812433615662850986180509509365546544326218783016544627191317039544878655753880310464650188089720832 [(12, 65), (12, 160), (20, 96), (20, 129), (33, 72), (33, 144), (36, 130), (48, 66), (48, 136), (65, 160), (66, 136), (72, 144), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c257 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 65) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 65) (decode 8 160) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book257.force sym bad

private theorem book258 : clauseBook blocks 7 1013065324433836171511818326096474890383898005985107770930082979831216759856549786667877237289970138586300691192225229083030666690823606775719264777090704054641880044486977912832 [(12, 65), (12, 160), (20, 96), (20, 129), (33, 80), (33, 136), (36, 66), (48, 72), (48, 130), (65, 160), (72, 130), (80, 136), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c258 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 65) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 65) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book258.force sym bad

private theorem book259 : clauseBook blocks 7 3039195973301508514535454978289427792900244333747922473766532861621647545570135097004535657266819908655584536618222198331133759830251327203733726169402198303530031192173640155136 [(12, 66), (12, 144), (18, 72), (18, 160), (36, 80), (36, 129), (48, 65), (48, 136), (65, 136), (66, 144), (72, 160), (80, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c259 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 66) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 129) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book259.force sym bad

private theorem book260 : clauseBook blocks 7 4052261297735344686047273304385899561535592023729708181017608760174771203319876923269225032774071257173407463261968282780507888996571299693418639219721112921394400535764493402112 [(12, 66), (12, 160), (18, 96), (18, 129), (20, 33), (20, 72), (33, 72), (36, 80), (36, 136), (65, 144), (66, 160), (80, 136), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c260 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 66) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 129) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book260.force sym bad

private theorem book261 : clauseBook blocks 7 1013065324433836171511818326096474890383898005951835735922742617368376418303993812433615664840279126148652400473943760279818724443179694795037438807650375318467174156471898210304 [(12, 66), (12, 160), (20, 129), (33, 72), (33, 144), (36, 80), (36, 130), (48, 65), (48, 136), (65, 136), (66, 160), (72, 144), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c261 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 66) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book261.force sym bad

private theorem book262 : clauseBook blocks 7 3039195973301508514535454978289443401642995913764532774974030808076711411681781651532698811380660875449343477715537957117191726413887755816644751930798901869672332001893509234688 [(12, 80), (12, 129), (18, 36), (18, 72), (20, 96), (20, 130), (36, 72), (48, 66), (48, 136), (65, 144), (66, 136), (80, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c262 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 129) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 130) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book262.force sym bad

private theorem book263 : clauseBook blocks 7 4052261297735344686047273304385899561535592023707526824786754178878641087750562869707275618314490272549533975421960498014343473582412309393609834638558188744368508884204805685248 [(12, 80), (12, 160), (18, 36), (18, 72), (18, 129), (20, 65), (33, 144), (36, 72), (36, 129), (66, 136), (72, 129), (80, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c263 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 129) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 129) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book263.force sym bad

private theorem book264 : clauseBook blocks 7 5065326622169180857559091630482374451919490029626090518430533527122302439446757260202769841194454374883543651615258078541130991140564738341870437771249131750195420700831916228608 [(12, 80), (12, 160), (18, 65), (18, 136), (33, 72), (33, 144), (36, 66), (36, 129), (65, 136), (66, 129), (72, 144), (80, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c264 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 129) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 129) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book264.force sym bad

private theorem book265 : clauseBook blocks 7 4052261297735344686047273304385899561535592023729708181017608760174771203319876923269225032774071257173402162720773948832722672298311777594342726023902437956172281054255242018816 [(12, 80), (12, 160), (18, 96), (18, 129), (20, 33), (20, 72), (33, 72), (36, 66), (36, 136), (65, 144), (66, 136), (80, 160), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c265 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 129) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book265.force sym bad

private theorem book266 : clauseBook blocks 7 5065326622169180857559091630482374451919490029637181198529127778492964580619659116385095263219419503150112306559488194768170033710787852949751618551048840379119238837724262694912 [(12, 80), (12, 160), (18, 96), (18, 129), (20, 65), (33, 66), (33, 136), (36, 72), (36, 144), (66, 136), (72, 144), (80, 160), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c266 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 129) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book266.force sym bad

private theorem book267 : clauseBook blocks 7 4052261297735344686047273304385899561535592023729708180356552791384522604367961615236453995432282756258054154213141706182355127686231534898085250133535282039228354757454863532032 [(12, 80), (12, 160), (18, 129), (20, 33), (20, 66), (20, 136), (33, 66), (33, 136), (36, 72), (65, 144), (66, 136), (80, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c267 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 129) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book267.force sym bad

private theorem book268 : clauseBook blocks 7 1013065324433836171511818326096474890383898005985107770930083610263315902168217183132518841079760729091483644564008388818843675120424736315847453279303874279670960233596250488832 [(12, 80), (12, 160), (20, 33), (20, 72), (33, 72), (36, 65), (36, 136), (48, 66), (48, 129), (65, 136), (66, 129), (80, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c268 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 36) (decode 8 65) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 129) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book268.force sym bad

private theorem book269 : clauseBook blocks 7 1013065324433836171511818326096474890383898005951835735261692637683069671312918770814939846841172815304733224549140005347015879051119741472950448135666741255855378317988868390912 [(12, 80), (12, 160), (33, 66), (33, 144), (36, 65), (36, 136), (48, 72), (48, 129), (65, 136), (66, 144), (72, 129), (80, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c269 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 65) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book269.force sym bad

private theorem book271 : clauseBook blocks 7 4052261297735344686047273304385902683284142339721939561953783214982927495277771676672246456887063262905621301425908513661152659109751038680386154168418255645854286951788014731264 [(12, 80), (18, 160), (20, 33), (20, 66), (20, 136), (33, 66), (33, 136), (36, 72), (36, 129), (65, 144), (66, 136), (72, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c271 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 129) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book271.force sym bad

private theorem book273 : clauseBook blocks 7 4052261297735344686047273304385905805032692655714170944212068031291333129360328554979205949441756830869184296914147620171346406857080516315545648368232011993822744561356225118208 [(12, 96), (12, 129), (18, 36), (18, 72), (20, 66), (20, 160), (33, 80), (33, 136), (36, 72), (65, 144), (66, 160), (80, 136), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c273 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 12) (decode 8 129) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book273.force sym bad
end EFL13M33Three.Vacancy.G59

module
public import EFL13.M33Three.FiveVacancyG59Base

@[expose] public section
namespace EFL13M33Three.Vacancy.G59
open EFLOuter8 EFLMask
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private theorem book211 : clauseBook blocks 7 5065326622169180857559091630482393182410791925546206771684456833916303680020889677406663327567374978270761315826289319497032941837935288602005342031284068333079806160219813183488 [(12, 96), (12, 144), (18, 65), (18, 136), (20, 129), (33, 80), (36, 72), (36, 130), (65, 136), (66, 160), (72, 130), (96, 144)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c211 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 96) (decode 8 144) := by
  simpa only [forces,or_false] using book211.force sym bad

private theorem book212 : clauseBook blocks 7 3039195973301508514535454978289427792900244333747922473766532231189548403258467700539894051985059608921039889932911580653111462149957839843271386207314612470484169480206639169536 [(12, 96), (12, 144), (18, 72), (18, 160), (20, 129), (36, 66), (48, 65), (48, 136), (65, 136), (72, 160), (80, 130), (96, 144)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c212 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 144) := by
  simpa only [forces,or_false] using book212.force sym bad

private theorem book213 : clauseBook blocks 7 3039195973301508514535454978289430914648794649740153855363758241763259297986605986723195297355093946637808745015651577119578695923143798167343048040716676168920209048240226566144 [(12, 96), (12, 144), (18, 72), (20, 66), (20, 160), (36, 130), (48, 65), (48, 136), (65, 136), (66, 160), (80, 129), (96, 144)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c213 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 144) := by
  simpa only [forces,or_false] using book213.force sym bad

private theorem book214 : clauseBook blocks 7 5065326622169180857559091630482393182410791925546206773667622218558652907629966015646410037861305502060291663891333019905117213909862534505101777697416918941507313944472403836928 [(12, 96), (12, 144), (18, 72), (20, 129), (33, 80), (33, 130), (36, 65), (36, 136), (65, 136), (66, 160), (80, 130), (96, 144)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c214 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 65) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 144) := by
  simpa only [forces,or_false] using book214.force sym bad

private theorem book215 : clauseBook blocks 7 1013065324433836171511818326096490499126649585879720606918382053502120738263070446027512059121298065027333241128976057652283803033863348568342198571267633861635486696830140416000 [(12, 96), (12, 144), (20, 33), (20, 130), (33, 130), (36, 72), (48, 65), (48, 136), (65, 136), (66, 160), (80, 129), (96, 144)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c215 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 130) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 144) := by
  simpa only [forces,or_false] using book215.force sym bad

private theorem book216 : clauseBook blocks 7 1013065324433836171511818326096493620875199901871951987854560606118921455246803276450703895683509617003497996922563826210838832555590048499700146465895563951753453155506274172928 [(12, 96), (12, 144), (20, 65), (33, 80), (33, 136), (36, 130), (48, 72), (48, 129), (66, 160), (72, 129), (80, 136), (96, 144)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c216 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 144) := by
  simpa only [forces,or_false] using book216.force sym bad

private theorem book217 : clauseBook blocks 7 5065326622169180857559091630482380695416590661610553281624988700430219940461370814892580340439688038237513747166566689566059279656441065264512098643611405017190770487196144107520 [(12, 96), (18, 65), (18, 136), (20, 66), (20, 160), (33, 72), (33, 144), (36, 130), (65, 136), (66, 160), (72, 144), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c217 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book217.force sym bad

private theorem book218 : clauseBook blocks 7 5065326622169180857559091630482380695416590661610553281624988700430219940461370814892580340439688038237513747166461377676125233534490716122318951296583160552340969821640041955328 [(12, 96), (18, 65), (18, 136), (20, 72), (20, 160), (33, 66), (33, 144), (36, 130), (65, 136), (66, 144), (72, 160), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c218 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book218.force sym bad

private theorem book219 : clauseBook blocks 7 5065326622169180857559091630482380695416590661643825319276548840245410252795749944237755659256454999878545821543968058391560404926241755642232491501538713443703159871519819038720 [(12, 96), (18, 72), (18, 129), (20, 66), (20, 160), (33, 80), (33, 136), (36, 130), (65, 144), (66, 160), (72, 129), (80, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c219 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 129) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 136) := by
  simpa only [forces,or_false] using book219.force sym bad

private theorem book220 : clauseBook blocks 7 5065326622169180857559091630482377573668040345618321900688814876054162790815143457954200521111133095830056146685384740402976217975226430203579685283017986185374797002836059095040 [(12, 96), (18, 72), (18, 160), (20, 65), (20, 136), (33, 66), (33, 144), (36, 130), (65, 136), (66, 144), (72, 160), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c220 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book220.force sym bad

private theorem book221 : clauseBook blocks 7 1013065324433836171511818326096490499126649585912992641925724937693357649062296006120340042751565548207443177104227420178695471490107101434171713655086383967191928757113872973824 [(12, 96), (20, 33), (20, 136), (33, 136), (36, 72), (36, 144), (48, 65), (48, 130), (65, 130), (66, 160), (72, 144), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c221 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 65) (decode 8 130) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book221.force sym bad

private theorem book222 : clauseBook blocks 7 1013065324433836171511818326096481133880998637936298499117203464565186200123613935305200584765900720985070375661313444983170026956940789508318548838816409964881022125212193259520 [(12, 96), (20, 65), (20, 160), (33, 72), (33, 144), (36, 130), (48, 66), (48, 136), (65, 160), (66, 136), (72, 144), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c222 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 65) (decode 8 160) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book222.force sym bad

private theorem book223 : clauseBook blocks 7 1013065324433836171511818326096481133880998637936298499117203464565186200123613935305200584765900720985070375661313443928616935411978421183905925739928452059685307455254395092992 [(12, 96), (20, 66), (20, 160), (33, 72), (33, 144), (36, 130), (48, 65), (48, 136), (65, 136), (66, 160), (72, 144), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c223 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book223.force sym bad

private theorem book224 : clauseBook blocks 7 1013065324433836171511818326096493620875199901905224025506121376366210909892849802260520816798097459920365466135370995645919131180755162285481001116347790430668758485172735705088 [(12, 96), (20, 129), (33, 72), (33, 144), (36, 80), (36, 130), (48, 65), (48, 136), (65, 136), (66, 160), (72, 144), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c224 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book224.force sym bad

private theorem book225 : clauseBook blocks 7 1013065324433836171511818326096493620875199901905224024845067929304358880187604080086316186160976302059397556639308949062291211670637192281770921189672818217678558084340757037056 [(12, 96), (20, 129), (33, 72), (33, 144), (36, 80), (36, 136), (48, 65), (48, 130), (65, 130), (66, 160), (72, 144), (80, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c225 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 65) (decode 8 130) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 136) := by
  simpa only [forces,or_false] using book225.force sym bad

private theorem book226 : clauseBook blocks 7 5065326622169180857559091630482377573668040345651593937679309275381567798366762634064659965477918187551041210658338784005803790825678703872746220408393861584069051455956085374976 [(12, 130), (18, 72), (18, 160), (20, 96), (20, 129), (33, 80), (33, 136), (36, 66), (65, 144), (72, 160), (80, 136), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c226 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 130) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book226.force sym bad

private theorem book227 : clauseBook blocks 7 3039195973301508514535454978289440279894445597716847998172279714891430746925288057538334756335405246679754830769645986387654142112998195763296335328371971145751602176228870586368 [(12, 144), (18, 36), (18, 65), (20, 96), (20, 136), (36, 65), (48, 72), (48, 130), (66, 160), (72, 130), (80, 129), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c227 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 36) (decode 8 65) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book227.force sym bad

private theorem book228 : clauseBook blocks 7 3039195973301508514535454978289440279894445597716847999494386609015134806335779501886744017609647562401690649761454142830554751222420720019724430041749224271986886311266723299328 [(12, 144), (18, 36), (18, 72), (20, 96), (20, 130), (36, 72), (48, 65), (48, 136), (65, 136), (66, 160), (80, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c228 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 130) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book228.force sym bad

private theorem book229 : clauseBook blocks 7 4052261297735344686047273304385902683284142339666486168732423517013706952858492707100930357505772495642330090780630149782987020649990821346503084204256602747533113588880991322112 [(12, 144), (18, 65), (18, 160), (20, 33), (20, 72), (33, 72), (36, 66), (36, 136), (65, 160), (66, 136), (80, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c229 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 65) (decode 8 160) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book229.force sym bad

private theorem book230 : clauseBook blocks 7 5065326622169180857559091630482393182410791925546206773667621903342603336474132317414089237209718297832165909170417327332823889949254200077275141400962859907463217221267219283968 [(12, 144), (18, 96), (18, 129), (20, 65), (33, 72), (33, 130), (36, 80), (36, 136), (66, 160), (72, 130), (80, 136), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c230 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 129) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book230.force sym bad

private theorem book231 : clauseBook blocks 7 4052261297735344686047273304385899561535592023707526822803587533372093575518151738538245703424917986208355806697842001786079719520138357709825573993712079431613526937512429223936 [(12, 160), (18, 36), (18, 65), (20, 66), (20, 136), (33, 72), (33, 144), (36, 65), (66, 136), (72, 144), (80, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c231 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 65) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book231.force sym bad

private theorem book233 : clauseBook blocks 7 4052261297735344686047273304385899561535592023696436143366048305143531319829664095691728915295010036943392669090734721230234611908573668149533490504349180428096024999121471406080 [(12, 18), (12, 65), (12, 160), (18, 65), (18, 160), (20, 136), (33, 66), (33, 144), (36, 72), (65, 160), (66, 144), (80, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c233 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 12) (decode 8 65) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 65) (decode 8 160) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book233.force sym bad

private theorem book234 : clauseBook blocks 7 4052261297735344686047273304385902683284142339688667526285387829377987268240801489102176245569082707368504605510916597481901499043894843093387150910327088272188316507742234738688 [(12, 18), (12, 65), (18, 65), (20, 72), (20, 160), (33, 66), (33, 144), (36, 80), (36, 136), (66, 144), (72, 160), (80, 136), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c234 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 12) (decode 8 65) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book234.force sym bad

private theorem book235 : clauseBook blocks 7 4052261297735344686047273304385902683284142339688667526285390035890334266331637376728421851124839609784974074493253631364506985031573711811249896186251871076266189152409415057408 [(12, 18), (12, 96), (18, 96), (20, 65), (20, 160), (33, 72), (33, 144), (36, 66), (36, 136), (65, 160), (66, 136), (72, 144), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c235 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 12) (decode 8 96) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 65) (decode 8 160) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book235.force sym bad

private theorem book236 : clauseBook blocks 7 2026130648867672343023636652192952902516346327884812170038834943476211597312811627078106337386735943494318007720896661546134918996660276258281000934519147309414393228781456195584 [(12, 18), (12, 96), (18, 96), (20, 72), (20, 160), (36, 80), (36, 136), (48, 66), (48, 129), (65, 144), (66, 129), (72, 160), (80, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c236 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 12) (decode 8 96) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 129) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 136) := by
  simpa only [forces,or_false] using book236.force sym bad

private theorem book237 : clauseBook blocks 7 4052261297735344686047273304385902683284142339688667526285388459810086410552468885566817848364226825054123108807575089720726415320181162015110181512098653970283928516962088386560 [(12, 18), (12, 129), (18, 129), (20, 72), (20, 160), (33, 66), (33, 144), (36, 65), (36, 136), (65, 136), (66, 144), (72, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c237 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 12) (decode 8 129) ∨ P (decode 8 18) (decode 8 129) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 65) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 65) (decode 8 136) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book237.force sym bad

private theorem book238 : clauseBook blocks 7 4052261297735344686047273304385899561535592023696436143366047674711432177517996699227087312997189155667560807949353164846561978546045581997389436318992461949672449102279901970432 [(12, 18), (12, 160), (18, 160), (20, 66), (20, 136), (33, 72), (33, 144), (36, 80), (36, 129), (66, 136), (72, 144), (80, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c238 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 129) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book238.force sym bad

private theorem book239 : clauseBook blocks 7 4052261297735344686047273304385899561535592023729708181017598673261184926333198579834959396008937156760154224107621290427803468480283209720445255679303766166293673777285111480320 [(12, 18), (12, 160), (18, 160), (20, 96), (20, 129), (33, 72), (33, 130), (36, 80), (36, 136), (65, 144), (72, 130), (80, 136), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c239 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book239.force sym bad

private theorem book240 : clauseBook blocks 7 4052261297735344686047273304385899561535592023729708180356545226199332896627952857660754765371815998899184547764599777751514522859362414825903018701050813429745900881506151170048 [(12, 18), (12, 160), (18, 160), (20, 96), (20, 129), (33, 80), (33, 136), (36, 72), (36, 130), (65, 144), (72, 130), (80, 136), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c240 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book240.force sym bad

private theorem book241 : clauseBook blocks 7 4052261297735344686047273304385902683284142339666486168071367548223458353906577399068159317677367812678048871496086665595046253406134686892525974939720610503461975936520614313984 [(12, 33), (12, 66), (12, 144), (18, 65), (18, 160), (20, 136), (33, 66), (33, 144), (36, 72), (65, 160), (66, 144), (80, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c241 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 66) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 65) (decode 8 160) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 80) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book241.force sym bad
end EFL13M33Three.Vacancy.G59

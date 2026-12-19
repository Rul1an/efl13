module
public import EFL13.M33Three.FiveVacancyG58Base

@[expose] public section
namespace EFL13M33Three.Vacancy.G58
open EFLOuter8 EFLMask
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private theorem book90 : clauseBook blocks 7 5935929635354508817452060504474654309393468426113862282780866026173690705682477389685304422944630149684597651745597647476009332131154820146412745339998670317589000372986314752 [(12, 18), (12, 33), (18, 33), (20, 72), (20, 160), (36, 80), (36, 130), (66, 136), (68, 144), (72, 160), (80, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c90 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 12) (decode 8 33) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book90.force sym bad

private theorem book91 : clauseBook blocks 7 7914572847139345089936080672644318823875783165667723854878117892766752570214798485846653187113076043636378042947099735467569293455634002852937146856471165583272214923455758336 [(12, 18), (12, 96), (18, 96), (20, 66), (20, 136), (33, 130), (36, 72), (36, 144), (66, 136), (68, 160), (72, 144), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c91 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 12) (decode 8 96) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 132) := by
  simpa only [forces,or_false] using book91.force sym bad

private theorem book92 : clauseBook blocks 7 5935929635354508817452060504487141303594732361767350359087397462503056526129380451871192059686915589664297926359295062754556520105952039398569923625611540996897433067439783936 [(12, 18), (12, 96), (18, 96), (20, 66), (20, 136), (33, 144), (48, 72), (48, 130), (66, 136), (68, 160), (72, 130), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c92 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 12) (decode 8 96) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 132) := by
  simpa only [forces,or_false] using book92.force sym bad

private theorem book93 : clauseBook blocks 7 7914572847139345089936080672631831829674519218923555679983954622816239849373702120072162181969315225639464698408508757081379963747244420668020726822242291889950131046083198976 [(12, 18), (12, 96), (18, 96), (20, 72), (20, 160), (33, 66), (33, 136), (36, 130), (66, 136), (68, 144), (72, 160), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c93 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 12) (decode 8 96) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 132) := by
  simpa only [forces,or_false] using book93.force sym bad

private theorem book94 : clauseBook blocks 7 7914572847139345089936080672644318823875783154577045078397380182849665080312049530667314076893334846267769509075363596757449592236681085406032432797869586889417997497147588608 [(12, 18), (12, 96), (18, 96), (20, 136), (33, 66), (33, 144), (36, 72), (36, 130), (66, 144), (68, 160), (72, 130), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c94 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 12) (decode 8 96) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 132) := by
  simpa only [forces,or_false] using book94.force sym bad

private theorem book95 : clauseBook blocks 7 1978643211784836272484020168175908011582946779470023938071491639076499999754940879493701547930386968639010505575095156110203229928422491039880440983610699032434630614514139136 [(12, 18), (12, 96), (18, 96), (33, 80), (33, 130), (36, 72), (36, 144), (48, 132), (66, 136), (68, 160), (72, 144), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c95 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 12) (decode 8 96) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book95.force sym bad

private theorem book96 : clauseBook blocks 7 1978643211784836272484020168175908011582946801651380168926072935206615569068994441443118494127553641442175428364565745741766225824187035694074102547941405899909872655194390528 [(12, 18), (12, 96), (18, 96), (33, 130), (36, 80), (36, 136), (48, 72), (48, 132), (66, 144), (68, 160), (72, 132), (80, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c96 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 12) (decode 8 96) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 136) := by
  simpa only [forces,or_false] using book96.force sym bad

private theorem book97 : clauseBook blocks 7 7914572847139345089936080672628710081124203226692174082749117999717352757891865431788487626382058105988577746714044797358863729624008979317460485211956190131660439845878104064 [(12, 18), (12, 160), (18, 160), (20, 72), (20, 130), (33, 66), (33, 136), (36, 80), (66, 136), (68, 144), (72, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c97 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 130) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book97.force sym bad

private theorem book98 : clauseBook blocks 7 7914572847139345089936080672628710081124203226692174082754161456510491251231037148921306008949108312615197323887542178914607182010760622275721511292581459333683688228637376512 [(12, 18), (12, 160), (18, 160), (20, 72), (33, 66), (33, 136), (36, 80), (36, 130), (66, 136), (68, 144), (80, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c98 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book98.force sym bad

private theorem book99 : clauseBook blocks 7 1978643211784836272484020168157177520281050826081734355020557332796010477945112666221744456970316627656217360530477778731014199335596691135570142406695347318003816154810810368 [(12, 18), (12, 160), (18, 160), (33, 80), (36, 66), (36, 144), (48, 72), (48, 130), (66, 144), (68, 136), (72, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c99 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book99.force sym bad

private theorem book100 : clauseBook blocks 7 18730491301895997751006012238252603678183113252177464380399075774973780858836637728918055110923251050895827852103275976011690263942614934083338240 [(12, 18), (20, 33), (20, 66), (33, 66), (36, 80), (36, 136), (48, 72), (48, 130), (68, 144), (72, 130), (80, 136), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c100 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book100.force sym bad

private theorem book101 : clauseBook blocks 7 3121748550316058775456240114296167421921794268416127455048913671587591124870374634985154951253726872111638252303564181987367188639799769563136000 [(12, 18), (20, 72), (20, 160), (33, 66), (36, 80), (36, 136), (48, 68), (48, 130), (68, 130), (72, 160), (80, 136), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c101 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 68) (decode 8 130) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book101.force sym bad

private theorem book102 : clauseBook blocks 7 7914572847139345089936080672631831829674519218923556341037401684668269554619424294276795803029891545320159738504931086050517951346716419891618445984224131892190216842838540288 [(12, 18), (20, 72), (20, 160), (33, 80), (33, 130), (36, 66), (36, 136), (66, 136), (68, 144), (72, 160), (80, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c102 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book102.force sym bad

private theorem book103 : clauseBook blocks 7 3121748550316058775456900688614833925794632292825174041933206922975822562153192150002508188473027495501527902281614591333942021394717822003707904 [(12, 18), (20, 72), (20, 160), (33, 80), (33, 132), (36, 66), (48, 68), (48, 136), (68, 136), (72, 160), (80, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c103 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book103.force sym bad

private theorem book104 : clauseBook blocks 7 3121748550316025503420571241358247381393669245406591371097991019938433621650709937878805108427270167564028941866490887321292590377248216489918464 [(12, 18), (20, 72), (20, 160), (33, 132), (36, 66), (36, 144), (48, 68), (48, 136), (66, 144), (68, 136), (72, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c104 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book104.force sym bad

private theorem book105 : clauseBook blocks 7 18730491301896008841684127183893127998514784018305259170950024427316745272564281110732274812134094930723339088421303708487715369414078502606471168 [(12, 18), (20, 96), (20, 136), (33, 66), (33, 132), (36, 80), (48, 72), (48, 130), (66, 132), (68, 144), (72, 130), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c105 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 132) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book105.force sym bad

private theorem book106 : clauseBook blocks 7 18730491301896008841684127504152634362809111055709297104917317435004866062907431627816003601843321489452666937996459828192309697890350807820271616 [(12, 18), (20, 96), (20, 136), (33, 66), (36, 80), (36, 130), (48, 72), (48, 132), (68, 144), (72, 132), (80, 130), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c106 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book106.force sym bad

private theorem book107 : clauseBook blocks 7 15608742751580027700981306755097177974148002815793281133397270695120691692696199879356310120819358194295285320510324351814474962269277586343329792 [(12, 18), (20, 96), (20, 136), (33, 68), (33, 130), (36, 80), (48, 72), (48, 132), (66, 160), (68, 130), (72, 132), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c107 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 68) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 130) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book107.force sym bad

private theorem book108 : clauseBook blocks 7 18730491301896008841684127504152634362809111055709297104917317435004866062907431417192223733751077588754382551701765771703379998289019695615967232 [(12, 18), (20, 96), (20, 136), (33, 72), (36, 80), (36, 130), (48, 66), (48, 132), (66, 132), (68, 144), (80, 130), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c108 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 66) (decode 8 132) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book108.force sym bad

private theorem book109 : clauseBook blocks 7 15608742751579994428944977305318863033177793098788839896152366185321789652241773593000209065117954304570268624556697069122140092195251346105958400 [(12, 18), (20, 96), (20, 136), (33, 130), (36, 72), (36, 144), (48, 66), (48, 132), (66, 132), (68, 160), (72, 144), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c109 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 66) (decode 8 132) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book109.force sym bad

private theorem book110 : clauseBook blocks 7 18730491301896008841684788560121424611408062971017329875957145839687830344126716276611278007634557800798492127206899543477157289102375831178575872 [(12, 18), (20, 96), (33, 66), (33, 136), (36, 80), (36, 130), (48, 72), (48, 132), (66, 136), (68, 144), (72, 132), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c110 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book110.force sym bad

private theorem book111 : clauseBook blocks 7 15608742751579983338268184315268758622750732648953879530311712087024758158854268383049891578138194007958507762592872373941412046917354320079880192 [(12, 18), (33, 72), (33, 144), (36, 80), (36, 130), (48, 68), (48, 136), (66, 160), (68, 136), (72, 144), (80, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c111 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book111.force sym bad

private theorem book112 : clauseBook blocks 7 15608742751579994428945638371374566868053731692440306932831446340287216112843601346229333302309529617550834173360844055110901573034817263081881600 [(12, 18), (33, 80), (33, 136), (36, 66), (36, 144), (48, 72), (48, 132), (66, 144), (68, 160), (72, 132), (80, 136), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c112 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book112.force sym bad

private theorem book113 : clauseBook blocks 7 1978643211784836272484020168172786263032630787238640358001616793578956612912513423662918767261448954367157101309500939191840357495102151166099299299588401887696039572959920128 [(12, 33), (12, 66), (20, 96), (20, 136), (33, 66), (36, 72), (36, 144), (48, 130), (68, 160), (72, 144), (80, 132), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c113 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 66) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book113.force sym bad

private theorem book114 : clauseBook blocks 7 1978643211784836272484020168169664514482314828279295751111136658289206896209494261137339210473357859626190924640930037559632950519689556745704638890893241059051386557102555136 [(12, 33), (12, 80), (18, 36), (20, 72), (20, 130), (33, 80), (48, 68), (48, 136), (66, 160), (68, 136), (72, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c114 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 80) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 130) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book114.force sym bad

private theorem book115 : clauseBook blocks 7 1978643211784836272484020168175908011582946801651380829820651108074782734130807525963971075033102813239552012926267546604920898879635240394296346702397497936399001419878760448 [(12, 33), (12, 80), (18, 36), (20, 96), (20, 130), (33, 80), (48, 72), (48, 132), (66, 136), (68, 144), (72, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c115 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 80) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 130) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book115.force sym bad

private theorem book116 : clauseBook blocks 7 3957286423569672544968040336329963783313681580048336398624149192710311876667081402449408793692722028349831810569435514324732617612318014875517860556883632223481960237799309312 [(12, 33), (12, 80), (18, 132), (33, 80), (36, 72), (36, 144), (48, 68), (48, 136), (66, 160), (68, 136), (72, 144), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c116 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 80) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book116.force sym bad

private theorem book117 : clauseBook blocks 7 3957286423569672544968040336317476789112417611122810010350538997009044631510401310846725134436646989601858626507242908915732799132587290194738266441825265658273794159127035904 [(12, 33), (12, 80), (18, 160), (33, 80), (36, 66), (36, 144), (48, 68), (48, 136), (66, 144), (68, 136), (72, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c117 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 80) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book117.force sym bad

private theorem book118 : clauseBook blocks 7 7914572847139345089936080672631831829674519230014234456298258258559757059083784409868495662122872423897610955125019763051648447448150173080904399684363885009209577961087303680 [(12, 33), (12, 130), (18, 72), (18, 160), (20, 96), (20, 136), (33, 130), (36, 80), (66, 132), (68, 144), (72, 160), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c118 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 130) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 66) (decode 8 132) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book118.force sym bad

private theorem book119 : clauseBook blocks 7 7914572847139345089936080672634953578224835222245615392472082634616906705311141348248314493354578421568569280819408939596637789349731405158768358446892687634728939943970734080 [(12, 33), (12, 130), (18, 96), (18, 136), (20, 72), (20, 160), (33, 130), (36, 80), (66, 132), (68, 144), (72, 160), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c119 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 130) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 66) (decode 8 132) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book119.force sym bad
end EFL13M33Three.Vacancy.G58

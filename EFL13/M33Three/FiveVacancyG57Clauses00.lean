module
public import EFL13.M33Three.FiveVacancyG57Base

@[expose] public section
namespace EFL13M33Three.Vacancy.G57
open EFLOuter8 EFLMask
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private theorem book0 : clauseBook blocks 7 494660802946209068121005042039294380070262742565139447315804446110588877328314553602086396796741903151957120516636038610439615645665687900177988265016560156621809077677195264 [(12, 18), (12, 160), (18, 160), (33, 136), (36, 192), (48, 66), (48, 132), (65, 144), (66, 132), (72, 130), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c0 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 132) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book0.force sym bad

private theorem book1 : clauseBook blocks 7 15608742751580005519623753637905029651822041163368604298953975114145223523515499742643564299340777930922918805450059214062419236335995560570912768 [(12, 18), (12, 192), (18, 192), (33, 136), (36, 72), (36, 129), (48, 132), (65, 144), (66, 160), (72, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c1 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 12) (decode 8 192) ∨ P (decode 8 18) (decode 8 192) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 129) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book1.force sym bad

private theorem book2 : clauseBook blocks 7 247330401473104534060502521032134184236395351298775881217035074035634145509802151202476932587511515885925437344193324619563591644945663198751727094778898639372847141860933632 [(12, 48), (12, 129), (18, 36), (18, 192), (33, 136), (36, 192), (48, 129), (65, 144), (66, 160), (72, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c2 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 129) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 18) (decode 8 192) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book2.force sym bad

private theorem book3 : clauseBook blocks 7 741991204419313602181507563062063318655710083897735529158251200157791193788281398133951527559942882972824974524408471378351819545906959084570995934217276435876921305051693056 [(12, 48), (12, 129), (18, 72), (18, 160), (33, 130), (36, 192), (48, 129), (65, 144), (66, 136), (72, 160), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c3 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 129) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book3.force sym bad

private theorem book4 : clauseBook blocks 7 741991204419313602181507563074550312856974052823259273853548704386389778697709151653226355163530463870016122025029322406026273393999117731979822839250689179006467957520859136 [(12, 48), (12, 129), (18, 96), (18, 136), (33, 130), (36, 192), (48, 129), (65, 144), (66, 160), (72, 132), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c4 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 129) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book4.force sym bad

private theorem book5 : clauseBook blocks 7 247330401473104534060502521035255932786711343530157478285437622960950956798972174103147847401530275572918733201773289553047181685231856360089146219199471217031047207878393856 [(12, 48), (12, 129), (18, 192), (33, 136), (36, 72), (36, 144), (48, 129), (65, 132), (66, 160), (72, 144), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c5 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 129) ∨ P (decode 8 18) (decode 8 192) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 65) (decode 8 132) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book5.force sym bad

private theorem book6 : clauseBook blocks 7 247330401473104534060502521032134184236395351298775881203795999953645600494476393728828678349004723491049047263762698035737029129722600433316533633137566984061820137117843456 [(12, 48), (12, 130), (18, 36), (18, 192), (33, 136), (36, 192), (48, 130), (65, 144), (66, 160), (72, 132), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c6 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 130) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 18) (decode 8 192) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book6.force sym bad

private theorem book7 : clauseBook blocks 7 741991204419313602181507563074550312856974052823259934099412247237118238008560119965313483735773988750465823180807684420525470083362292750512948354101671195234221500171026432 [(12, 48), (12, 130), (18, 96), (18, 132), (33, 136), (36, 192), (48, 130), (65, 144), (66, 160), (72, 129), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c7 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 130) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book7.force sym bad

private theorem book8 : clauseBook blocks 7 15608742751580005519624414371407801189128575205384972890418468138055608852251146087899927789414403609344883260954486465963625674778019569881579520 [(12, 48), (12, 192), (18, 72), (18, 132), (33, 136), (36, 129), (48, 192), (65, 144), (66, 160), (72, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c8 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 192) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 129) ∨ P (decode 8 48) (decode 8 192) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book8.force sym bad

private theorem book9 : clauseBook blocks 7 15608742751580005519624414364788264148134302697722094153594341018802212654812951047684614497501122351733351878236889735142884289258780153186615296 [(12, 48), (12, 192), (18, 72), (18, 132), (33, 136), (36, 130), (48, 192), (65, 144), (66, 160), (72, 132), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c9 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 192) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 192) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book9.force sym bad

private theorem book10 : clauseBook blocks 7 3121748550316036594098026097797605487861330048704881287734808881980570104277961815083542512322341228915874193880198294416291631036659421843292160 [(12, 48), (12, 192), (18, 72), (18, 160), (33, 136), (36, 129), (48, 192), (65, 144), (66, 132), (72, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c10 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 192) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 129) ∨ P (decode 8 48) (decode 8 192) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 132) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book10.force sym bad

private theorem book11 : clauseBook blocks 7 15608742751580005519624415170165270802437457796705673800527320578450034409915904555868455918869106569972488455309451259581571192606749879735156736 [(12, 48), (12, 192), (18, 96), (18, 129), (33, 136), (36, 130), (48, 192), (65, 144), (66, 160), (72, 132), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c11 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 192) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 129) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 192) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book11.force sym bad

private theorem book12 : clauseBook blocks 7 15608742751580005519624414371407801189128575205384972890415981521873559919040369703220652027999834818181034940719445740554636880038513174558801920 [(12, 48), (12, 192), (18, 96), (18, 132), (33, 136), (36, 129), (48, 192), (65, 144), (66, 160), (72, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c12 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 192) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 129) ∨ P (decode 8 48) (decode 8 192) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book12.force sym bad

private theorem book13 : clauseBook blocks 7 15608742751580005519624414364788264148134302697722094153591854402620163721602174663005338736086553560569503558001849009733895494519273757863837696 [(12, 48), (12, 192), (18, 96), (18, 132), (33, 136), (36, 130), (48, 192), (65, 144), (66, 160), (72, 129), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c13 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 192) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 192) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book13.force sym bad

private theorem book14 : clauseBook blocks 7 15608742751579994428945638371689782917624887526138539253632595250727868497484785349100736560929782425097082835012914194136657374240893459652149248 [(12, 48), (12, 192), (18, 129), (33, 136), (36, 72), (36, 144), (48, 192), (65, 132), (66, 160), (72, 144), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c14 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 192) ∨ P (decode 8 18) (decode 8 129) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 192) ∨ P (decode 8 65) (decode 8 132) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book14.force sym bad

private theorem book15 : clauseBook blocks 7 15608742751580005519624414371407801189128575205384972890418468138055608852251146298524511126528777005180938628295351103753816475876242078503534592 [(12, 48), (12, 192), (18, 132), (33, 136), (36, 72), (36, 129), (48, 192), (65, 144), (66, 160), (72, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c15 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 192) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 129) ∨ P (decode 8 48) (decode 8 192) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book15.force sym bad

private theorem book16 : clauseBook blocks 7 15608742751580005519624414364788264148134302697722094153594341018802212654812951258309197834615495747569407245577754372933150648220728576131989504 [(12, 48), (12, 192), (18, 132), (33, 136), (36, 72), (36, 130), (48, 192), (65, 144), (66, 160), (72, 130), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c16 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 192) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 192) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book16.force sym bad

private theorem book17 : clauseBook blocks 7 3121748550316025503419249453777981892915118290271583933400563053988933198860617372617637405703921537843970236387238279200150250562746483482820608 [(12, 48), (12, 192), (18, 160), (33, 136), (36, 66), (36, 144), (48, 192), (65, 132), (66, 144), (72, 129), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c17 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 192) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 192) ∨ P (decode 8 65) (decode 8 132) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book17.force sym bad

private theorem book19 : clauseBook blocks 7 3121748550316036594098026091178068446867057541042002550910681762727173906839766985492812557523433367140398178503466201385816604479368428093702144 [(12, 48), (12, 192), (18, 160), (33, 136), (36, 72), (36, 130), (48, 192), (65, 144), (66, 132), (72, 130), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c19 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 192) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 192) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 132) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book19.force sym bad

private theorem book20 : clauseBook blocks 7 3121748550316025503419249453777981892915118290271583933400563053988933198860617161993857537611677637145685850092544222711220550961415371278516224 [(12, 48), (12, 192), (18, 160), (33, 136), (36, 72), (36, 144), (48, 192), (65, 132), (66, 129), (72, 144), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c20 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 192) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 192) ∨ P (decode 8 65) (decode 8 132) ∨ P (decode 8 66) (decode 8 129) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book20.force sym bad

private theorem book21 : clauseBook blocks 7 741991204419313602181507563062063318655710094988412322478647724518789567953863830699398726416210497437705020210003302483482614514209637191323688689431781513913954458830635008 [(12, 66), (12, 129), (18, 72), (18, 160), (33, 136), (36, 192), (48, 130), (65, 144), (66, 129), (72, 160), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c21 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 66) ∨ P (decode 8 12) (decode 8 129) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 129) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book21.force sym bad

private theorem book22 : clauseBook blocks 7 741991204419313602181507563062063318655710039535018439902851211867501033240884207645275870216916209461269279805722454670583471983700806553527176941833423771857287774585487360 [(12, 66), (12, 144), (18, 72), (18, 160), (33, 136), (36, 192), (48, 130), (65, 132), (66, 144), (72, 160), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c22 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 66) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 65) (decode 8 132) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book22.force sym bad

private theorem book23 : clauseBook blocks 7 247330401473104534060502521019647190035131393463928268782067495275009957012571777307192052983598243355055868042226533750283637345957383990387583481267293752024436164523982848 [(12, 66), (12, 160), (18, 36), (18, 192), (33, 136), (36, 192), (48, 129), (65, 144), (66, 160), (72, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c23 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 66) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 18) (decode 8 192) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book23.force sym bad

private theorem book24 : clauseBook blocks 7 741991204419313602181507563058941570105394102757030724443792767608308970545913512222405252191195892924735248270363465544870535307818803047785993946727737165273643075575480320 [(12, 66), (12, 160), (18, 72), (18, 132), (33, 136), (36, 192), (48, 130), (65, 144), (66, 160), (72, 132), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c24 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 66) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book24.force sym bad

private theorem book25 : clauseBook blocks 7 741991204419313602181507563058941570105394102757030724443792767608308970545913512222402765575013843991524471885684189783455966516654954727550953221318748370534136680252702720 [(12, 66), (12, 160), (18, 96), (18, 132), (33, 136), (36, 192), (48, 130), (65, 144), (66, 160), (72, 129), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c25 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 66) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book25.force sym bad

private theorem book26 : clauseBook blocks 7 741991204419313602181507563058941570105394102757030724931431996294887045277078912501782616642862746136015616548828419721487148045622364625660250073868739337543804846545567744 [(12, 66), (12, 160), (18, 129), (33, 136), (36, 192), (48, 72), (48, 132), (65, 144), (66, 160), (72, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c26 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 66) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 129) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book26.force sym bad

private theorem book27 : clauseBook blocks 7 247330401473104534060502521035255932786711354620836255083913110845763527069539308650042075406016031698707697026292862090146405374023366868263185652984857735127995781386076160 [(12, 96), (12, 129), (18, 36), (18, 192), (33, 136), (36, 192), (48, 130), (65, 144), (66, 160), (72, 132), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c27 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 12) (decode 8 129) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 18) (decode 8 192) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book27.force sym bad

private theorem book28 : clauseBook blocks 7 741991204419313602181507563077672061407290056145320307820660469145373624399713945202750316546885837152818568257537313561873478238254427382000417863908373416099253632878247936 [(12, 96), (12, 129), (18, 72), (18, 132), (33, 136), (36, 192), (48, 130), (65, 144), (66, 160), (72, 132), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c28 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 12) (decode 8 129) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book28.force sym bad

private theorem book29 : clauseBook blocks 7 741991204419313602181507563062063318655710094988413644585541848222848978445308179108657016719107760653671080567170654095111224493110540905623402012592847743072019986924961792 [(12, 96), (12, 129), (18, 160), (33, 130), (36, 192), (48, 66), (48, 136), (65, 144), (66, 136), (72, 132), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c29 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 12) (decode 8 129) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book29.force sym bad

private theorem book30 : clauseBook blocks 7 741991204419313602181507563062063318655710094988412322160909946551064487586045651331837640752629021240818726512742448827434703891817027115018905583256462035206570209133461504 [(12, 96), (12, 129), (18, 160), (33, 136), (36, 192), (48, 66), (48, 132), (65, 144), (66, 132), (72, 130), (96, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c30 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 12) (decode 8 129) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 66) (decode 8 132) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 96) (decode 8 129) := by
  simpa only [forces,or_false] using book30.force sym bad
end EFL13M33Three.Vacancy.G57

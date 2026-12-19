module
public import EFL13.M33Three.FiveVacancyG58Base

@[expose] public section
namespace EFL13M33Three.Vacancy.G58
open EFLOuter8 EFLMask
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private theorem book150 : clauseBook blocks 7 3957286423569672544968040336333085531863997583370394789807292710915939763041379306334419675057233897266378321537530119132439160603808837447690089105422111812843465978715045888 [(12, 66), (18, 96), (18, 136), (33, 80), (33, 130), (36, 72), (36, 144), (48, 132), (68, 160), (72, 144), (80, 130), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c150 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 66) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book150.force sym bad

private theorem book151 : clauseBook blocks 7 1978643211784836272484020168175908011582946801651379507865060688164878123814514691539261277802293290102320336112407715955431572196615964660313155324073048927113067401362538496 [(12, 80), (12, 130), (18, 36), (20, 96), (20, 136), (33, 66), (48, 72), (48, 132), (68, 144), (72, 132), (80, 130), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c151 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 130) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book151.force sym bad

private theorem book152 : clauseBook blocks 7 3957286423569672544968040336314355040562101618891428413120745830703296033367736339695865977477021617863038860887122602812669307161427463263616860452755117796709206622172348416 [(12, 80), (12, 160), (18, 33), (36, 66), (36, 144), (48, 68), (48, 136), (66, 144), (68, 136), (72, 132), (80, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c152 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book152.force sym bad

private theorem book153 : clauseBook blocks 7 7914572847139345089936080672628710081124203226692174082754161456510491251231037148921306008949108312609896782693207025925857289508531866728238411198672585721150939964186296320 [(12, 80), (12, 160), (18, 36), (18, 72), (20, 66), (20, 136), (33, 130), (36, 72), (66, 136), (68, 144), (80, 160), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c153 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book153.force sym bad

private theorem book154 : clauseBook blocks 7 7914572847139345089936080672628710081124203226692174082277554789558903630679309879869968856362863786394346739797704468908101038960501607172571446579584646129953967793435049984 [(12, 80), (12, 160), (18, 36), (18, 72), (20, 66), (20, 136), (33, 132), (36, 72), (66, 136), (68, 144), (80, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c154 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book154.force sym bad

private theorem book155 : clauseBook blocks 7 7914572847139345089936080672628710081124203237782852859076030277443716200949877014416864079013822362093420014070810376293450241554889055039691433356148067451090879579055718400 [(12, 80), (12, 160), (18, 36), (18, 72), (20, 96), (20, 136), (33, 130), (36, 72), (66, 132), (68, 144), (80, 160), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c155 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 66) (decode 8 132) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book155.force sym bad

private theorem book156 : clauseBook blocks 7 3957286423569672544968040336314355040562101641072785305187643077669303848111421165533692611657427660370863113112493163414409476211914379272409935572586560179926370948927717376 [(12, 80), (12, 160), (18, 36), (18, 72), (33, 66), (33, 136), (36, 72), (48, 130), (66, 136), (68, 144), (80, 160), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c156 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book156.force sym bad

private theorem book157 : clauseBook blocks 7 1978643211784836272484020168157177520281050859353769362038138560875488456794097003982941914339825070559014758368778675697203684839125138794257718207891338722854559238422790144 [(12, 80), (12, 160), (18, 36), (20, 33), (20, 72), (33, 72), (48, 68), (48, 136), (66, 132), (68, 136), (80, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c157 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 132) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book157.force sym bad

private theorem book158 : clauseBook blocks 7 7914572847139345089936080672628710081124203226692174082754161456510491251231037148921306008949108312609896782903831609262971662904367922095579275836462776522249162472808251392 [(12, 80), (12, 160), (18, 36), (20, 66), (20, 136), (33, 72), (33, 130), (66, 136), (68, 144), (72, 130), (80, 160), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c158 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book158.force sym bad

private theorem book159 : clauseBook blocks 7 1978643211784836272484020168157177520281050859353770023247932783314811455554142409304942411039539336952131146809269396827367298043258160858582357950203495284246950990114193408 [(12, 80), (12, 160), (18, 36), (20, 72), (20, 130), (33, 66), (48, 68), (48, 136), (68, 136), (72, 130), (80, 160), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c159 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 130) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book159.force sym bad

private theorem book160 : clauseBook blocks 7 1978643211784836272484020168157177520281050848263090585557400850958400966891348048803603301443320282977048380089915267145038457472181374467327473587085291916472044446524899328 [(12, 80), (12, 160), (18, 36), (33, 68), (33, 136), (48, 72), (48, 132), (66, 144), (68, 136), (72, 132), (80, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c160 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 33) (decode 8 68) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book160.force sym bad

private theorem book161 : clauseBook blocks 7 3957286423569672544968040336314355040562101629982105206436098898271155914194147055128494793766239025701299329188520696189070350205816728800492554953750587247864901015716233216 [(12, 80), (12, 160), (18, 68), (18, 136), (33, 72), (36, 66), (36, 144), (48, 132), (66, 144), (68, 136), (80, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c161 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book161.force sym bad

private theorem book162 : clauseBook blocks 7 3957286423569672544968040336314355040562101629982107850014411589743824574441399393211901138802544434618870589681451688645952087274973558666980156929661405595139972413524017152 [(12, 80), (12, 160), (18, 132), (33, 66), (36, 72), (36, 144), (48, 68), (48, 136), (68, 136), (72, 144), (80, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c162 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book162.force sym bad

private theorem book163 : clauseBook blocks 7 3957286423569672544968040336314355040562101629982107850014411589743824574441399393211901138802544434618870589576139798711905965324624416473832809901416940745339306857421864960 [(12, 80), (12, 160), (18, 132), (33, 72), (36, 66), (36, 144), (48, 68), (48, 136), (66, 144), (68, 136), (80, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c163 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 80) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book163.force sym bad

private theorem book164 : clauseBook blocks 7 3957286423569672544968040336333085531863997583370397433385605402388608423288631644417826020093539306178649040625375632361493365785839697865628678779268520100391992724660682752 [(12, 80), (18, 96), (18, 132), (33, 72), (33, 130), (36, 144), (48, 68), (48, 136), (66, 160), (68, 136), (72, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c164 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book164.force sym bad

private theorem book165 : clauseBook blocks 7 3957286423569672544968040336333085531863997583370394789807292710915939763041379306334419675057233897261077780237884683147687405141506481669152631549153312291671764611570335744 [(12, 80), (18, 96), (18, 136), (33, 72), (33, 130), (36, 144), (48, 66), (48, 132), (66, 132), (68, 160), (72, 130), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c165 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 80) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 66) (decode 8 132) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book165.force sym bad

private theorem book166 : clauseBook blocks 7 3957286423569672544968040336333085531863997572279716013316468087412575286460286916889443302380155876859655325106642549957155067849000553917089969218665077015613348105534046208 [(12, 96), (12, 130), (18, 136), (33, 66), (33, 144), (36, 80), (48, 72), (48, 132), (66, 144), (68, 160), (72, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c166 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 12) (decode 8 130) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book166.force sym bad

private theorem book167 : clauseBook blocks 7 7914572847139345089936080672644318823875783132395688186486830096470950559082687935946857302291485209185152148807188408718235844228231661762126247100199446676457683043477356544 [(12, 96), (12, 144), (18, 33), (20, 66), (20, 136), (36, 72), (36, 130), (66, 136), (68, 160), (72, 130), (80, 132), (96, 144)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c167 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 144) := by
  simpa only [forces,or_false] using book167.force sym bad

private theorem book168 : clauseBook blocks 7 7914572847139345089936080672644318823875783132395688847540277158322980264328410110151487939412643070153061644763923102412109232395852523279058826746927194816857418319353872384 [(12, 96), (12, 144), (18, 33), (20, 72), (20, 130), (36, 66), (36, 136), (66, 136), (68, 160), (72, 130), (80, 132), (96, 144)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c168 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 130) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 144) := by
  simpa only [forces,or_false] using book168.force sym bad

private theorem book169 : clauseBook blocks 7 7914572847139345089936080672644318823875783132395687525428339577825782360497794044609408282603277141590623075466332553600526759773160872900637299546900783009209203457299316736 [(12, 96), (12, 144), (18, 36), (18, 136), (20, 72), (20, 130), (33, 66), (36, 136), (68, 160), (72, 130), (80, 132), (96, 144)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c169 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 130) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 144) := by
  simpa only [forces,or_false] using book169.force sym bad

private theorem book170 : clauseBook blocks 7 1978643211784836272484020168172786263032630753966605350184647663787027439804811920350006181044773531776396020106466272579376023469354335786996682035210551880714753709084508160 [(12, 96), (12, 144), (18, 36), (33, 80), (33, 132), (48, 68), (48, 136), (66, 160), (68, 136), (72, 130), (80, 132), (96, 144)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c170 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 144) := by
  simpa only [forces,or_false] using book170.force sym bad

private theorem book171 : clauseBook blocks 7 3957286423569672544968040336329963783313681580048336398624149192710311876667081402449405809753303569640579960664642248651388878976710527787132495099091011826496301980809428992 [(12, 96), (18, 33), (18, 132), (33, 132), (36, 72), (36, 144), (48, 66), (48, 136), (66, 136), (68, 160), (72, 144), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c171 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book171.force sym bad

private theorem book172 : clauseBook blocks 7 3957286423569672544968040336333085531863997572279717995851420630619491228140160515033855775429403838062556243357857821254496755454034727488280785970467953333135306122076356608 [(12, 96), (18, 72), (18, 132), (33, 66), (33, 144), (36, 80), (36, 136), (48, 130), (66, 144), (68, 160), (72, 132), (80, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c172 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 136) := by
  simpa only [forces,or_false] using book172.force sym bad

private theorem book173 : clauseBook blocks 7 3957286423569672544968040336317476789112417611122810010509407885992907171694310400530501201359310039627589763016761411835540440187979108445574805823064611687002368975560507392 [(12, 96), (18, 72), (18, 160), (33, 68), (33, 144), (36, 80), (36, 136), (48, 130), (66, 132), (68, 144), (72, 160), (80, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c173 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 96) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 33) (decode 8 68) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 132) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 136) := by
  simpa only [forces,or_false] using book173.force sym bad

private theorem book174 : clauseBook blocks 7 3957286423569672544968040336333085531863997539007679683876776686057882063421625909917835660327693797853781667460429766221974596598961763931654524675197977042313995456738230272 [(12, 144), (18, 96), (18, 136), (33, 66), (36, 80), (36, 130), (48, 72), (48, 132), (68, 160), (72, 132), (80, 130), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c174 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book174.force sym bad

private theorem book175 : clauseBook blocks 7 7914572847139345089936080672628710081124203204510815868577848357443854779326322116107808909242861444861777984764872922641037934653032502658371802335831756266643619416090083328 [(12, 160), (18, 68), (18, 136), (20, 33), (20, 72), (33, 72), (36, 66), (36, 144), (66, 144), (68, 136), (80, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c175 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book175.force sym bad

private theorem book176 : clauseBook blocks 7 3957286423569672544968040336314355040562101629982105206594967787255018454378056144812273844628320534445116551558647951520853366286558292900538192821863614787060266185133129728 [(12, 160), (18, 68), (18, 136), (33, 80), (36, 66), (36, 144), (48, 72), (48, 130), (66, 144), (68, 136), (72, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c176 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book176.force sym bad

private theorem book177 : clauseBook blocks 7 3957286423569672544968040336314355040562101629982105206436098898271155914194147055128494793766239025706599870593480432514934616103881539715315871282167634923327942128216047616 [(12, 160), (18, 68), (18, 136), (33, 80), (36, 66), (36, 144), (48, 72), (48, 132), (66, 144), (68, 136), (72, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c177 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book177.force sym bad

private theorem book178 : clauseBook blocks 7 3957286423569672544968040336314355040562101618891429073531152151430167837869064579466152837299278133944019655166143119736111225024293525262720483170913751380364776139864932352 [(12, 160), (18, 72), (18, 132), (33, 66), (33, 144), (36, 80), (48, 68), (48, 136), (66, 144), (68, 136), (72, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c178 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book178.force sym bad

private theorem book179 : clauseBook blocks 7 3957286423569672544968040336314355040562101629982107850014411589743824574441399393211901138802544434624171130559850368363541484431017116653974396954253606818605902952677769216 [(12, 160), (18, 72), (18, 132), (33, 80), (36, 66), (36, 144), (48, 68), (48, 136), (66, 144), (68, 136), (72, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c179 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book179.force sym bad
end EFL13M33Three.Vacancy.G58

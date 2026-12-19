module
public import EFL13.M33Three.FiveVacancyG58Base

@[expose] public section
namespace EFL13M33Three.Vacancy.G58
open EFLOuter8 EFLMask
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private theorem book0 : clauseBook blocks 7 12486994201264024378921594423316326760774440392677284074617802827832359901584053670729363607056300791956443001265491729807742189466851676027617280 [(12, 18), (20, 33), (20, 72), (33, 72), (36, 80), (36, 136), (48, 130), (66, 160), (68, 144), (80, 136), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c0 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book0.force sym bad

private theorem book1 : clauseBook blocks 7 12486994201263991106885925875681369877679135746243503057452058427685120030451808452020138809252633435853511060992038934558314058391898552153407488 [(12, 18), (20, 33), (36, 72), (36, 144), (48, 66), (48, 136), (66, 136), (68, 160), (72, 144), (80, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c1 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book1.force sym bad

private theorem book2 : clauseBook blocks 7 12486994201263991106885925875681369877679135746243503057452058427685120030451808451994829535055554339013725158037665623568589361239819564997410816 [(12, 18), (20, 33), (36, 72), (36, 144), (48, 68), (48, 136), (66, 160), (68, 136), (72, 144), (80, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c2 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book2.force sym bad

private theorem book3 : clauseBook blocks 7 3121748550316047684777463792427346488696844549576261959489351637164312281420677110689991342089955388826057156222393707813808128255209019923234816 [(12, 18), (20, 72), (20, 160), (33, 66), (36, 80), (36, 136), (48, 130), (68, 144), (72, 160), (80, 136), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c3 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book3.force sym bad

private theorem book4 : clauseBook blocks 7 3121748550316047684777463474689568520971764181758082591931249913001294804387315180354953330252455023472550785777750628421848400790560906089070592 [(12, 18), (20, 72), (20, 160), (33, 66), (36, 80), (36, 136), (48, 132), (68, 144), (72, 160), (80, 136), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c4 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book4.force sym bad

private theorem book5 : clauseBook blocks 7 3121748550316047684777463787383889695558351210404544826670969070114105654801099937193413255368632497212185179007538208489800027728852033581613056 [(12, 18), (20, 72), (20, 160), (33, 130), (36, 80), (36, 136), (48, 66), (68, 144), (72, 160), (80, 136), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c5 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book5.force sym bad

private theorem book6 : clauseBook blocks 7 15608742751579983338266201149884116273523123572615639783598931540318919700595967411843975496917737788391665513918909338898533276595217513144385536 [(12, 18), (20, 96), (20, 136), (33, 66), (33, 144), (36, 72), (48, 130), (66, 144), (68, 160), (80, 132), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c6 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book6.force sym bad

private theorem book7 : clauseBook blocks 7 15608742751579994428944977633143554587179860144950453529347233043585220382514289870329206719420229948289289930477221728463377122209504829041016832 [(12, 18), (20, 96), (20, 136), (33, 66), (36, 72), (36, 144), (48, 130), (68, 160), (72, 144), (80, 132), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c7 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book7.force sym bad

private theorem book8 : clauseBook blocks 7 15608742751579994428944977633143554587179860144950453529347233043585220382514289975641498387977416646207317614147654047358472522758616083351994368 [(12, 18), (20, 96), (20, 136), (33, 66), (36, 144), (48, 72), (48, 130), (68, 160), (72, 130), (80, 132), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c8 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book8.force sym bad

private theorem book9 : clauseBook blocks 7 15608742751579994428944977628100097794041366805778736396528850476535013755894712591520336964141720358757390269591933910244273621134036588388417536 [(12, 18), (20, 96), (20, 136), (33, 72), (33, 130), (36, 144), (48, 66), (68, 160), (72, 130), (80, 132), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c9 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book9.force sym bad

private theorem book10 : clauseBook blocks 7 15608742751579983338266201149884116273523123572615639783598931540318919700595967306532085562871615838042523320771562310653992868930826042718814208 [(12, 18), (20, 96), (20, 136), (33, 72), (33, 144), (36, 66), (48, 130), (68, 160), (72, 144), (80, 132), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c10 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book10.force sym bad

private theorem book11 : clauseBook blocks 7 15608742751579983338266201147362387876953876903029781217189740256793816387286178719783796519510954392235587332164134560991988818667647549548003328 [(12, 18), (20, 96), (20, 136), (33, 72), (33, 144), (36, 130), (48, 66), (68, 160), (72, 144), (80, 132), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c11 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book11.force sym bad

private theorem book12 : clauseBook blocks 7 15608742751580027700981306755097177974148002815793281133397270695120691690929352709368478157511449373269024694922242542605181595200658872199020544 [(12, 18), (20, 96), (20, 136), (33, 80), (33, 130), (36, 72), (48, 132), (66, 160), (68, 144), (80, 130), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c12 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book12.force sym bad

private theorem book13 : clauseBook blocks 7 15608742751580027700981306437359400006422922447975101765839168970957674213895990779033440145673949007915518324477599463213221867736010758364856320 [(12, 18), (20, 96), (20, 136), (33, 80), (33, 132), (36, 72), (48, 130), (66, 160), (68, 144), (80, 132), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c13 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book13.force sym bad

private theorem book14 : clauseBook blocks 7 15608742751580027700981306755097177974148002815793281133397270695120691692696199879459154155651933571929970894420158758375895953871376327802617856 [(12, 18), (20, 96), (20, 136), (33, 130), (36, 80), (48, 72), (48, 132), (66, 160), (68, 144), (72, 132), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c14 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book14.force sym bad

private theorem book15 : clauseBook blocks 7 15608742751579983338266201147362387876953876903029781217189740256793816387286178825096088188068141090153615015834566879887159777080484718182400000 [(12, 18), (20, 96), (20, 136), (33, 144), (36, 72), (36, 130), (48, 66), (68, 160), (72, 130), (80, 132), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c15 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book15.force sym bad

private theorem book16 : clauseBook blocks 7 15608742751579994428945638689112344835778812060258486300387061448268184663733574519124481125211466259635115119687661443748224713421529852399321088 [(12, 18), (20, 96), (33, 66), (33, 136), (36, 72), (36, 144), (48, 130), (66, 136), (68, 160), (72, 144), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c16 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 132) := by
  simpa only [forces,or_false] using book16.force sym bad

private theorem book17 : clauseBook blocks 7 15608742751579994428945638689112344835778812060258486300387061448268184663733574624436772793768652957553142803358093762643320113970641106710298624 [(12, 18), (20, 96), (33, 66), (33, 136), (36, 144), (48, 72), (48, 130), (66, 136), (68, 160), (72, 130), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c17 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 132) := by
  simpa only [forces,or_false] using book17.force sym bad

private theorem book18 : clauseBook blocks 7 15608742751579983338267523261821696770721027403231705325678588349684848263034536604122634374454088460734173699192441741223763609218602003758841856 [(12, 18), (20, 96), (33, 72), (33, 144), (36, 66), (36, 136), (48, 130), (66, 136), (68, 160), (72, 144), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c18 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 132) := by
  simpa only [forces,or_false] using book18.force sym bad

private theorem book19 : clauseBook blocks 7 15608742751579994428946960796006468539838222551702834709648335690583906599552566643218451850072615990712893520893685374993911795319222912774307840 [(12, 18), (20, 96), (33, 130), (36, 72), (36, 144), (48, 66), (48, 136), (66, 136), (68, 160), (72, 144), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c19 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 132) := by
  simpa only [forces,or_false] using book19.force sym bad

private theorem book20 : clauseBook blocks 7 15608742751580027700982628867034758471345906646409346675476927504486620255134769177049702967234406194621621272841038188945591136295426374519226368 [(12, 18), (20, 96), (33, 130), (36, 80), (36, 136), (48, 72), (48, 132), (66, 160), (68, 144), (72, 132), (80, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c20 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 136) := by
  simpa only [forces,or_false] using book20.force sym bad

private theorem book21 : clauseBook blocks 7 15608742751579983338267523261821696770721027403231705325678588349684848263034536814747217711568461856570229066533306379013954410316824512380796928 [(12, 18), (20, 96), (33, 144), (36, 66), (36, 136), (48, 72), (48, 130), (66, 136), (68, 160), (72, 130), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c21 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 132) := by
  simpa only [forces,or_false] using book21.force sym bad

private theorem book22 : clauseBook blocks 7 3121748550316047684776802736458556240097892634268229188449523232481348000201392777831591941970279171234315018023250949214246738690517759497863168 [(12, 18), (20, 160), (33, 66), (33, 136), (36, 80), (48, 72), (48, 130), (66, 136), (68, 144), (72, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c22 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book22.force sym bad

private theorem book23 : clauseBook blocks 7 3121748550316047684778124843352679944157303125712577597710797474797069936020384691300979329717055506476038051888410242669743019489988311250894848 [(12, 18), (20, 160), (33, 72), (33, 130), (36, 80), (48, 66), (48, 136), (66, 136), (68, 144), (72, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c23 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 18) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book23.force sym bad

private theorem book24 : clauseBook blocks 7 1978643211784836272484020168163421017381682832725854441388172023389652948790218344677510354207891904899630769217276229605270488141132667532869498847061756666913367348425523200 [(12, 33), (12, 80), (18, 36), (20, 160), (33, 80), (48, 72), (48, 130), (66, 136), (68, 144), (72, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c24 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 80) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book24.force sym bad

private theorem book25 : clauseBook blocks 7 1978643211784836272484020168163421017381682832725854440911565356438065328238491075626173201621647378684080726321773672587514237593102407977202534227973817075716395177674276864 [(12, 33), (12, 80), (18, 36), (20, 160), (33, 80), (48, 72), (48, 132), (66, 136), (68, 144), (72, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c25 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 80) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book25.force sym bad

private theorem book26 : clauseBook blocks 7 1978643211784836272484020168163421017381682821635175003853987251620535753641747215293540606866992846571946974502046622768860304270459868811757624365794732157676600902566281216 [(12, 33), (18, 36), (20, 72), (20, 160), (48, 66), (48, 136), (66, 136), (68, 144), (72, 160), (80, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c26 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book26.force sym bad

private theorem book27 : clauseBook blocks 7 1978643211784836272484020168163421017381682832725854441380606838199945208781460768978282780357316594965001944546053018591848015365249028723694389129906907525220359284390363136 [(12, 48), (12, 130), (18, 36), (20, 72), (20, 160), (33, 80), (48, 130), (66, 136), (68, 144), (72, 160), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c27 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 130) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book27.force sym bad

private theorem book28 : clauseBook blocks 7 1978643211784836272484020168169664514482314817188616974784224380562843453151482678508961265871884374161422191137498356392183762996222857396726762660412880327503184917321220096 [(12, 48), (12, 130), (18, 36), (20, 72), (33, 80), (33, 136), (48, 130), (66, 160), (68, 144), (80, 136), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c28 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 130) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book28.force sym bad

private theorem book29 : clauseBook blocks 7 1978643211784836272484020168169664514482314817188616313728255590314244501236174645737919448174255770733634285380959661377260871651945953551328290364800841700499554777704693760 [(12, 48), (12, 130), (18, 36), (20, 96), (20, 136), (33, 80), (48, 130), (66, 160), (68, 144), (72, 132), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c29 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 130) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book29.force sym bad
end EFL13M33Three.Vacancy.G58

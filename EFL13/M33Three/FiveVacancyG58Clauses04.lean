module
public import EFL13.M33Three.FiveVacancyG58Base

@[expose] public section
namespace EFL13M33Three.Vacancy.G58
open EFLOuter8 EFLMask
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private theorem book120 : clauseBook blocks 7 3957286423569672544968040336326842034763365554544917811534171390736721264306083750291017872401041238500177906245970304851115223870208467745519246664091290818926338458190348288 [(12, 33), (12, 144), (18, 36), (18, 72), (33, 144), (36, 72), (48, 68), (48, 136), (66, 160), (68, 136), (80, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c120 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book120.force sym bad

private theorem book121 : clauseBook blocks 7 3957286423569672544968040336317476789112417611122810010350538997009044631510401310846725134436646989610692861409885663889420539844629772039193956650622978846685380148346224640 [(12, 33), (18, 72), (18, 160), (36, 66), (36, 144), (48, 68), (48, 136), (66, 144), (68, 136), (72, 160), (80, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c121 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book121.force sym bad

private theorem book122 : clauseBook blocks 7 7914572847139345089936080672634953578224835188973579063196303579039214515795561148093303787408011648146490267123921548113299039375652527142057643567455184092655549723571126272 [(12, 33), (18, 96), (18, 136), (20, 72), (20, 160), (36, 66), (36, 144), (66, 144), (68, 130), (72, 160), (80, 132), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c122 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 130) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book122.force sym bad

private theorem book123 : clauseBook blocks 7 1978643211784836272484020168163421017381682810544496888267827714571615428800811344635053082906328001432731255727189146946230298239253617229457201542302224477111881084600057856 [(12, 33), (20, 72), (20, 160), (36, 66), (36, 144), (48, 68), (48, 136), (66, 144), (68, 136), (72, 160), (80, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c123 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book123.force sym bad

private theorem book124 : clauseBook blocks 7 3957286423569672544968040336329963783313681591139014514051439840775369661324108183424117266791305364755831389678796618134903772767491638294086853316536199142936740537898631168 [(12, 48), (12, 66), (18, 132), (33, 80), (33, 136), (36, 72), (36, 144), (48, 66), (68, 160), (72, 144), (80, 136), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c124 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 66) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book124.force sym bad

private theorem book125 : clauseBook blocks 7 1978643211784836272484020168163421017381682832725854441388172023389652948790218344677510354207891904906698157371075868317002232455843869714822044540778883363563404735048318976 [(12, 48), (12, 66), (20, 72), (20, 160), (33, 130), (36, 80), (36, 136), (48, 66), (68, 144), (72, 160), (80, 136), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c125 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 66) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 48) (decode 8 66) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book125.force sym bad

private theorem book126 : clauseBook blocks 7 1978643211784836272484020168169664514482314795007258760761736713686931028091505018246424834460668808519899955806575165391381050724939205715201469095703062012457492837283397632 [(12, 48), (12, 130), (18, 36), (20, 66), (20, 136), (33, 72), (33, 144), (48, 130), (66, 136), (68, 160), (72, 144), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c126 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 130) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book126.force sym bad

private theorem book127 : clauseBook blocks 7 18730491301895997751006012238252603678183113252177464380399075774973780860603484583072257837903239903304674255517065405420083619570053484243845120 [(12, 48), (18, 36), (18, 72), (20, 66), (20, 136), (33, 80), (33, 130), (36, 72), (66, 136), (68, 144), (80, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c127 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book127.force sym bad

private theorem book128 : clauseBook blocks 7 18730491301895997751006011920514825710458032884359285012840974050810763383570122652737219826065739537951167885072422326028123892105405370409680896 [(12, 48), (18, 36), (18, 72), (20, 66), (20, 136), (33, 80), (33, 132), (36, 72), (66, 136), (68, 144), (80, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c128 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 20) (decode 8 66) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book128.force sym bad

private theorem book129 : clauseBook blocks 7 18730491301895997751006011920514825710458032884359285012839482081101534027177350635549949757223097918553498364098154018499312880606025871077146624 [(12, 48), (18, 36), (18, 72), (20, 96), (20, 136), (33, 66), (33, 132), (36, 72), (66, 132), (68, 144), (80, 130), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c129 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 66) (decode 8 132) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book129.force sym bad

private theorem book130 : clauseBook blocks 7 6243497100632017734800185946285784066503312386541398643180942741179847622399708890738063843416589723229952227607330187252932345447163959321821184 [(12, 48), (18, 68), (18, 136), (20, 72), (20, 160), (33, 66), (33, 144), (36, 80), (66, 144), (68, 136), (72, 160), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c130 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 160) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book130.force sym bad

private theorem book131 : clauseBook blocks 7 15608742751580005519623754113881264504267350047699408708688829879508466679033059564181981116759411256237119319263461230133113556671980553732358144 [(12, 48), (18, 68), (18, 136), (33, 80), (33, 130), (36, 72), (36, 144), (66, 160), (68, 136), (72, 144), (80, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c131 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book131.force sym bad

private theorem book132 : clauseBook blocks 7 15608742751580005519623753637274597552679729495972139657351677293263940463483016668679424099003160708206859763596496611045173965475008382981111808 [(12, 48), (18, 68), (18, 136), (33, 80), (33, 132), (36, 72), (36, 144), (66, 160), (68, 136), (72, 144), (80, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c132 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book132.force sym bad

private theorem book133 : clauseBook blocks 7 18730491301896008841686110185365424570741359571562692101063382251945229226185090462794564569236777712575912355701677548339046611924513973034024960 [(12, 48), (18, 72), (18, 132), (20, 96), (20, 130), (33, 66), (36, 80), (36, 136), (68, 144), (72, 132), (80, 136), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c133 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 130) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 136) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book133.force sym bad

private theorem book134 : clauseBook blocks 7 18730491301896008841684788078471300866681949080118343691802108009629507290366098338701397313397757476635904935541824198394620631523712309076688896 [(12, 48), (18, 72), (18, 132), (20, 96), (20, 136), (33, 66), (36, 80), (36, 130), (68, 144), (72, 132), (80, 130), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c134 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book134.force sym bad

private theorem book135 : clauseBook blocks 7 18730491301896008841684788075949572470112702410532485125392916726104403975289462687174723940453798530086050431106912551856997623138927614613258240 [(12, 48), (18, 72), (18, 132), (20, 96), (20, 136), (33, 80), (33, 130), (36, 66), (68, 144), (72, 132), (80, 130), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c135 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book135.force sym bad

private theorem book136 : clauseBook blocks 7 15608742751580005519625075426430943289014059619598308699054849811416644922268646546603120637654631115105077845687159040823144457617481213421813760 [(12, 48), (18, 72), (18, 132), (33, 80), (33, 136), (36, 66), (36, 144), (66, 144), (68, 160), (72, 132), (80, 136), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c136 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book136.force sym bad

private theorem book137 : clauseBook blocks 7 3121748550316047684776802257330160891941025412955101570701190069766079326539786515429667921404702759693562566901486324559878884638415761897947136 [(12, 48), (18, 72), (18, 160), (20, 96), (20, 136), (33, 66), (33, 132), (36, 80), (66, 132), (68, 144), (72, 160), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c137 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 66) (decode 8 132) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book137.force sym bad

private theorem book138 : clauseBook blocks 7 3121748550316047684776802252286704098802532073783384437882807502715872703453903471489055024827845374427756725366019767920387906838305725342547968 [(12, 48), (18, 72), (18, 160), (20, 96), (20, 136), (33, 66), (33, 132), (36, 130), (66, 132), (68, 144), (72, 160), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c138 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 20) (decode 8 96) ∨ P (decode 8 20) (decode 8 136) ∨ P (decode 8 33) (decode 8 66) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 66) (decode 8 132) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book138.force sym bad

private theorem book139 : clauseBook blocks 7 3121748550316036594098687152820747587746814462918217096371190555341606177829156403292082002312876047344563023312921459746375613250147054400831488 [(12, 48), (18, 72), (18, 160), (33, 68), (33, 136), (36, 66), (36, 144), (66, 144), (68, 136), (72, 160), (80, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c139 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 33) (decode 8 68) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 160) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book139.force sym bad

private theorem book140 : clauseBook blocks 7 15608742751579994428948282106034418928015685454015876133605164338966981525944671225194677382498772710295830067080829823559903943999757011451379712 [(12, 48), (18, 96), (18, 132), (33, 72), (33, 144), (36, 80), (36, 130), (66, 160), (68, 136), (72, 144), (80, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c140 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book140.force sym bad

private theorem book141 : clauseBook blocks 7 15608742751580005519625075426430943289014059619598308699052363195234595989057870161923844876240062323941229525452118315414155662877974818099036160 [(12, 48), (18, 96), (18, 132), (33, 80), (33, 136), (36, 66), (36, 144), (66, 144), (68, 160), (72, 130), (80, 136), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c141 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 132) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 136) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book141.force sym bad

private theorem book142 : clauseBook blocks 7 15608742751580005519623753637274597552679729495972139657349190677081891530272239968165715632238542453354728475736908044861689409941821267975864320 [(12, 48), (18, 96), (18, 136), (33, 80), (33, 132), (36, 66), (36, 144), (66, 144), (68, 160), (72, 130), (80, 132), (96, 136)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c142 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 96) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 66) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 66) (decode 8 144) ∨ P (decode 8 68) (decode 8 160) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 132) ∨ P (decode 8 96) (decode 8 136) := by
  simpa only [forces,or_false] using book142.force sym bad

private theorem book143 : clauseBook blocks 7 12486994201264024378920933364825808115606241807783392737168783139624292308821827605276074421533822485828840296827188472935325743108394639863840768 [(12, 48), (18, 136), (20, 33), (20, 72), (20, 130), (33, 72), (33, 130), (36, 80), (66, 160), (68, 144), (72, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c143 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 130) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book143.force sym bad

private theorem book144 : clauseBook blocks 7 3121748550316047684778124843352679944157303125712577597710797474797069936020384691300979329717055506386835071094287750103600147570330768343302144 [(12, 48), (18, 160), (20, 33), (20, 72), (20, 130), (33, 72), (33, 130), (36, 80), (66, 136), (68, 144), (72, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c144 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 48) ∨ P (decode 8 18) (decode 8 160) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 130) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 66) (decode 8 136) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book144.force sym bad

private theorem book145 : clauseBook blocks 7 3957286423569672544968040336314355040562101641072783982757967719204380863912986920624054853123898714336691723394838399381877761577145404650469553607441873319028652875899207680 [(12, 66), (12, 160), (18, 33), (18, 136), (33, 136), (36, 80), (48, 72), (48, 132), (66, 160), (68, 144), (72, 132), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c145 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 66) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 33) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 33) (decode 8 136) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book145.force sym bad

private theorem book146 : clauseBook blocks 7 1978643211784836272484020168157177520281050859353770023250454511711380702223728267871351602323064440270741476590352035390455722496156081413626066809191095107378056690745212928 [(12, 66), (12, 160), (18, 36), (20, 72), (33, 80), (33, 130), (48, 68), (48, 136), (66, 160), (68, 136), (80, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c146 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 66) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 36) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 136) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book146.force sym bad

private theorem book147 : clauseBook blocks 7 3957286423569672544968040336314355040562101629982105206594967787255018454378056144812273844628320534445116551453334052914251920598364723254775419340365997183517372137986850816 [(12, 66), (12, 160), (18, 68), (18, 136), (33, 80), (36, 72), (36, 144), (48, 130), (66, 160), (68, 136), (72, 144), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c147 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 66) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book147.force sym bad

private theorem book148 : clauseBook blocks 7 3957286423569672544968040336314355040562101629982105206436098898271155914194147055128494793766239025706599870488166533908333170415687970069553097800670017319785048081069768704 [(12, 66), (12, 160), (18, 68), (18, 136), (33, 80), (36, 72), (36, 144), (48, 132), (66, 160), (68, 136), (72, 144), (96, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c148 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 66) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 136) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 96) (decode 8 130) := by
  simpa only [forces,or_false] using book148.force sym bad

private theorem book149 : clauseBook blocks 7 7914572847139345089936080672628710081124203226692173421698192666261892299315729116150266180544425348333978039344058392708351002902195053789135333314890446042694818966288728064 [(12, 66), (12, 160), (18, 136), (20, 33), (20, 72), (33, 72), (36, 80), (36, 130), (66, 160), (68, 144), (80, 130), (96, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c149 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 12) (decode 8 66) ∨ P (decode 8 12) (decode 8 160) ∨ P (decode 8 18) (decode 8 136) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 66) (decode 8 160) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 80) (decode 8 130) ∨ P (decode 8 96) (decode 8 132) := by
  simpa only [forces,or_false] using book149.force sym bad
end EFL13M33Three.Vacancy.G58

module
public import EFL13.M33Three.FiveVacancyG60Base

@[expose] public section
namespace EFL13M33Three.Vacancy.G60
open EFLOuter8 EFLMask
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private theorem book60 : clauseBook blocks 7 1236652007365522670302617353597688626715497178667036459888084139373472335110847256282752774792995683397484057718640008987781251169707436187597699497601759135712314139357478912 [(10, 68), (12, 144), (18, 65), (20, 72), (20, 129), (33, 80), (33, 132), (36, 192), (48, 130), (72, 129), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c60 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 68) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 132) := by
  simpa only [forces,or_false] using book60.force sym bad

private theorem book61 : clauseBook blocks 7 1236652007365522670302617353597688626715497178667036459881464602332478062603184377545928647673742287200045862678424695695867969912095904804880102766781093308056800636985933824 [(10, 68), (12, 144), (18, 65), (20, 72), (20, 130), (33, 80), (33, 132), (36, 192), (48, 129), (72, 130), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c61 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 68) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 130) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 132) := by
  simpa only [forces,or_false] using book61.force sym bad

private theorem book62 : clauseBook blocks 7 1236652007365522670302617353597688626715497178667036460204876269192483947977570738687907429785836787124958860669933594674416239587208021013968299005935426046913277117713088512 [(10, 80), (10, 129), (12, 144), (18, 65), (20, 72), (33, 68), (33, 130), (36, 192), (48, 132), (68, 130), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c62 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 80) ∨ P (decode 8 10) (decode 8 129) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 33) (decode 8 68) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 68) (decode 8 130) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book62.force sym bad

private theorem book63 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824620134466052512293429356715640400221169146037336710154296865447405956857095248545137311016714017974260357803148735361843200 [(10, 80), (10, 129), (12, 144), (18, 68), (20, 33), (20, 72), (33, 72), (36, 192), (48, 132), (65, 130), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c63 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 80) ∨ P (decode 8 10) (decode 8 129) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 65) (decode 8 130) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book63.force sym bad

private theorem book64 : clauseBook blocks 7 741991204419313602181612311558394246645234480464612780376750157006689497764507004347274627663350697145763518133786919634410431203847290171836887657609669835411019879407419392 [(10, 80), (10, 129), (12, 144), (18, 68), (20, 33), (20, 192), (33, 192), (36, 130), (48, 65), (72, 132), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c64 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 80) ∨ P (decode 8 10) (decode 8 129) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 192) ∨ P (decode 8 33) (decode 8 192) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book64.force sym bad

private theorem book65 : clauseBook blocks 7 1236652007365522670302617353597688626715497178667036459887138491224758867609752559320349328061673769647925498844859476530533521324401310226554556703489180043040246599736360960 [(10, 80), (10, 129), (12, 144), (18, 68), (20, 65), (33, 72), (33, 132), (36, 192), (48, 130), (72, 132), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c65 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 80) ∨ P (decode 8 10) (decode 8 129) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book65.force sym bad

private theorem book66 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824619329089045857990274257732060753285702970207466021840566972686931941651585242992395242357403529362690375943548505845399552 [(10, 80), (10, 132), (12, 144), (18, 65), (20, 33), (20, 72), (33, 72), (36, 192), (48, 129), (68, 130), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c66 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 80) ∨ P (decode 8 10) (decode 8 132) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 68) (decode 8 130) ∨ P (decode 8 80) (decode 8 132) := by
  simpa only [forces,or_false] using book66.force sym bad

private theorem book67 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824619326882533510992183421844434507677660597123000622694502275192991507977241073133963105652042974134066053805186415956328448 [(10, 80), (10, 132), (12, 144), (18, 65), (20, 33), (36, 192), (48, 68), (48, 130), (68, 130), (72, 129), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c67 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 80) ∨ P (decode 8 10) (decode 8 132) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 68) (decode 8 130) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 132) := by
  simpa only [forces,or_false] using book67.force sym bad

private theorem book68 : clauseBook blocks 7 1236652007365522670302617353597688626715497178667036459235902132810750915189204584545175679091315838985672596211749163277205449782548617658068663265805580608196681580087869440 [(10, 80), (10, 132), (12, 144), (18, 65), (20, 72), (20, 130), (33, 68), (36, 192), (48, 129), (72, 130), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c68 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 80) ∨ P (decode 8 10) (decode 8 132) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 130) ∨ P (decode 8 33) (decode 8 68) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 132) := by
  simpa only [forces,or_false] using book68.force sym bad

private theorem book69 : clauseBook blocks 7 1236652007365522670302617353597688626715497178667036459237478213058606694357695746149181423643519028556491214078415873863214523338375606040831859358045582013402120178074910720 [(10, 80), (10, 132), (12, 144), (18, 68), (20, 72), (20, 129), (33, 130), (36, 192), (48, 65), (72, 129), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c69 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 80) ∨ P (decode 8 10) (decode 8 132) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 132) := by
  simpa only [forces,or_false] using book69.force sym bad

private theorem book70 : clauseBook blocks 7 1236652007365522670302617353597688626715497211939072789648035047092459885186912301188391864550642745663471522248873643123214853290345506439769315789536902373365563598032601088 [(10, 80), (12, 130), (18, 65), (20, 129), (33, 68), (33, 144), (36, 192), (48, 72), (48, 132), (68, 144), (72, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c70 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 80) ∨ P (decode 8 12) (decode 8 130) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 68) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 132) := by
  simpa only [forces,or_false] using book70.force sym bad

private theorem book72 : clauseBook blocks 7 1236652007365522670302617353597688626715497211939072788679691342809869164065942611687262411677003073354279551791478964262780163823904021560445553010615248521498431279297724416 [(10, 132), (12, 80), (12, 130), (18, 68), (20, 129), (33, 72), (33, 144), (36, 192), (48, 65), (72, 144), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c72 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 132) ∨ P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 130) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book72.force sym bad

private theorem book73 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824619329089045857990274257732060753285702970207466032441649361331526910443226403041234943844848308976048876772661028236296192 [(10, 132), (12, 144), (18, 65), (20, 33), (20, 72), (33, 72), (36, 192), (48, 68), (48, 129), (68, 129), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c73 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 132) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 68) (decode 8 129) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book73.force sym bad

private theorem book74 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824619326882533510992183421844434507677660597123000633295584347926422479805465983837391149605649398702493600887489860779114496 [(10, 132), (12, 144), (18, 65), (20, 33), (20, 72), (33, 72), (36, 192), (48, 68), (48, 130), (68, 130), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c74 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 132) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 68) (decode 8 130) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book74.force sym bad

private theorem book75 : clauseBook blocks 7 989321605892418136242114832578041436680365818475145843652152262347350160285475523616939971748353402462689881330158694510287029695044480340133070674584188434176251976512176128 [(10, 144), (12, 33), (12, 80), (18, 68), (20, 129), (33, 80), (36, 192), (48, 72), (48, 132), (65, 130), (72, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c75 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 144) ∨ P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 80) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 65) (decode 8 130) ∨ P (decode 8 72) (decode 8 132) := by
  simpa only [forces,or_false] using book75.force sym bad

private theorem book76 : clauseBook blocks 7 247330401473104534060607269519099866574971837715582982804476267157460411060717087447757681078562543997614752150776461682131073062140955105621744256367321144794510640782770176 [(10, 20), (10, 33), (12, 48), (12, 192), (18, 65), (20, 33), (36, 80), (36, 129), (48, 192), (68, 130), (72, 132), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c76 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 10) (decode 8 33) ∨ P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 192) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 129) ∨ P (decode 8 48) (decode 8 192) ∨ P (decode 8 68) (decode 8 130) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book76.force sym bad

private theorem book77 : clauseBook blocks 7 247330401473104534060607269519099866574971804443546653516719001696064299864604059102303316535251529835547395392805014231145704610569272140072227203102632537843280851343769600 [(10, 20), (10, 33), (12, 48), (12, 192), (18, 68), (20, 33), (36, 72), (36, 144), (48, 192), (65, 130), (72, 144), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c77 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 10) (decode 8 33) ∨ P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 192) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 192) ∨ P (decode 8 65) (decode 8 130) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book77.force sym bad

private theorem book78 : clauseBook blocks 7 247330401473104534060607269519099866574971815534225430001869736307147971439128266772858511501161657998914365372419578214999769809848981001664321216940905219071296416811843584 [(10, 20), (10, 33), (12, 48), (12, 192), (18, 68), (20, 33), (36, 80), (36, 129), (48, 192), (65, 144), (72, 130), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c78 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 10) (decode 8 33) ∨ P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 192) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 129) ∨ P (decode 8 48) (decode 8 192) ∨ P (decode 8 65) (decode 8 144) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book78.force sym bad

private theorem book79 : clauseBook blocks 7 1483982408838627204363119874617335816750628527768248299958494356053662853731702354570439035432795133810521774668972698013754769964073218624358410600253386571829830294536454144 [(10, 20), (10, 33), (12, 144), (18, 68), (20, 33), (36, 80), (36, 129), (48, 65), (48, 130), (65, 130), (72, 132), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c79 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 10) (decode 8 33) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 129) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 65) (decode 8 130) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book79.force sym bad

private theorem book80 : clauseBook blocks 7 1483982408838627204363119874617335816750628527768248299958494356053662853731702354570439035432795133810521774563660456562011466359601301627003363942689619990124274752501579776 [(10, 20), (10, 33), (12, 144), (18, 68), (20, 33), (36, 80), (36, 129), (48, 72), (48, 130), (65, 132), (72, 130), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c80 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 10) (decode 8 33) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 129) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 65) (decode 8 132) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book80.force sym bad

private theorem book81 : clauseBook blocks 7 989321605892418136242114832578041436680365851747182173260169034173040598518992589896457115360743216460995303964227576770880130436392993764278905963268797277931849901127237632 [(10, 20), (10, 65), (12, 48), (12, 129), (18, 68), (20, 65), (33, 72), (33, 144), (36, 192), (48, 129), (72, 144), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c81 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 10) (decode 8 65) ∨ P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 129) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book81.force sym bad

private theorem book82 : clauseBook blocks 7 741991204419313602181612311558394246645234513736649109829365416393800109984795536471889015802766472153315955102008960322588444259901894654540104516626918914042367613509566464 [(10, 20), (10, 65), (12, 48), (12, 129), (18, 68), (20, 65), (33, 192), (36, 72), (36, 144), (48, 129), (72, 144), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c82 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 10) (decode 8 65) ∨ P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 129) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 33) (decode 8 192) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book82.force sym bad

private theorem book83 : clauseBook blocks 7 247330401473104534060607269519099866574971815534225429997456711613151789767353014281642426754992727204155929369853645477078124901224660015909242645954180676691717782142713856 [(10, 20), (10, 65), (12, 48), (12, 192), (18, 68), (20, 65), (33, 130), (36, 72), (36, 144), (48, 192), (72, 144), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c83 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 10) (decode 8 65) ∨ P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 192) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 192) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book83.force sym bad

private theorem book84 : clauseBook blocks 7 104748499452676539840466433013590087176248115108434665199934960939812619037337177455552459611946777396170176299377811514367765073534431736290164252606464 [(10, 20), (10, 192), (12, 80), (12, 129), (18, 65), (20, 192), (33, 72), (36, 144), (48, 68), (48, 130), (68, 130), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c84 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 10) (decode 8 192) ∨ P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 129) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 20) (decode 8 192) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 68) (decode 8 130) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book84.force sym bad

private theorem book85 : clauseBook blocks 7 247330401473104534060607269519099866574971815534225429997456711613151789767353014281642426754992727204155929369879456919414034932525552782017472570257193562279353892059742208 [(10, 20), (12, 48), (12, 192), (18, 65), (33, 68), (33, 130), (36, 72), (36, 144), (48, 192), (68, 130), (72, 144), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c85 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 192) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 33) (decode 8 68) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 192) ∨ P (decode 8 68) (decode 8 130) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book85.force sym bad

private theorem book86 : clauseBook blocks 7 247330401473104534060607269519099866574971804443546653518925514043062390700491685347911358908335995232926613341508766924696832875363990226285873118788497951760330892964265984 [(10, 20), (12, 48), (12, 192), (18, 65), (33, 72), (33, 144), (36, 80), (36, 129), (48, 192), (68, 130), (72, 144), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c86 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 192) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 129) ∨ P (decode 8 48) (decode 8 192) ∨ P (decode 8 68) (decode 8 130) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book86.force sym bad

private theorem book87 : clauseBook blocks 7 247330401473104534060607269519099866574971815534225429997456711613151789767353014281642426754992727200622235240374110277663727619857058537317421979786666141837190860204146688 [(10, 20), (12, 48), (12, 192), (18, 65), (33, 80), (33, 130), (36, 72), (36, 144), (48, 192), (68, 129), (72, 144), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c87 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 192) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 72) ∨ P (decode 8 36) (decode 8 144) ∨ P (decode 8 48) (decode 8 192) ∨ P (decode 8 68) (decode 8 129) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book87.force sym bad

private theorem book88 : clauseBook blocks 7 247330401473104534060607269519099866574971804443546653518925514043062390700491685347911358908335995232926613341431784549014050622476308104799654297861456443521286930859819008 [(10, 20), (12, 48), (12, 192), (18, 68), (33, 72), (33, 144), (36, 80), (36, 129), (48, 192), (65, 130), (72, 144), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c88 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 12) (decode 8 48) ∨ P (decode 8 12) (decode 8 192) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 80) ∨ P (decode 8 36) (decode 8 129) ∨ P (decode 8 48) (decode 8 192) ∨ P (decode 8 65) (decode 8 130) ∨ P (decode 8 72) (decode 8 144) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book88.force sym bad

private theorem book89 : clauseBook blocks 7 989321605892418136242114832578041436680365851747182173251342984785048235175442084914024945868405354857343655862144016509446182183832095638255391789331446901681192490690936832 [(10, 20), (12, 80), (12, 130), (18, 65), (33, 68), (33, 144), (36, 192), (48, 72), (48, 129), (68, 144), (72, 129), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c89 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 12) (decode 8 80) ∨ P (decode 8 12) (decode 8 130) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 33) (decode 8 68) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 68) (decode 8 144) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book89.force sym bad

private theorem book90 : clauseBook blocks 7 989321605892418136242324329576946789760046673706421586473273164512674757161881459990154045679313201775365448626923019321978903053045094839358861178495305513292081099763089408 [(10, 20), (12, 144), (18, 72), (18, 129), (33, 80), (33, 130), (36, 192), (48, 65), (48, 132), (65, 132), (72, 129), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c90 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 72) ∨ P (decode 8 18) (decode 8 129) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 65) (decode 8 132) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book90.force sym bad
end EFL13M33Three.Vacancy.G60

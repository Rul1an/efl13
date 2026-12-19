module
public import EFL13.M33Three.FiveVacancyG60Base

@[expose] public section
namespace EFL13M33Three.Vacancy.G60
open EFLOuter8 EFLMask
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private theorem book0 : clauseBook blocks 7 741991204419313602181612311558394246645234480464612780058381946939822105729292360338114228118306403851003791234887413944173193151636665535521016839359021422761626102564651008 [(10, 20), (10, 33), (12, 144), (18, 65), (20, 33), (36, 192), (48, 72), (48, 132), (68, 130), (72, 132), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c0 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 10) (decode 8 33) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 68) (decode 8 130) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book0.force sym bad

private theorem book1 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824619813260897999285634818216905503850429407027302187921058017002922802062457811080723383840204921418168886157055778659237888 [(10, 20), (10, 65), (12, 144), (18, 68), (20, 65), (33, 72), (33, 132), (36, 192), (48, 129), (72, 132), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c1 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 10) (decode 8 65) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book1.force sym bad

private theorem book2 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824619811054385652287543982329279258242387033942836788774993003597818371424697391876879589601006011144613610271884611202056192 [(10, 20), (10, 65), (12, 144), (18, 68), (20, 65), (33, 72), (33, 132), (36, 192), (48, 130), (72, 132), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c2 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 10) (decode 8 65) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book2.force sym bad

private theorem book3 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824620289867564950873255369944174555187581993271828403471101123130063156933081754947038306848034178296299278452250458032439296 [(10, 20), (10, 65), (12, 144), (18, 68), (20, 65), (33, 130), (36, 192), (48, 72), (48, 129), (72, 129), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c3 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 10) (decode 8 65) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 132) := by
  simpa only [forces,or_false] using book3.force sym bad

private theorem book4 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824620128792163620012624350147458625800488758105854265808355144557439720376571153066441327386513728326764138834755233658175488 [(10, 20), (10, 65), (12, 144), (18, 68), (20, 65), (33, 130), (36, 192), (48, 72), (48, 132), (72, 132), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c4 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 10) (decode 8 65) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book4.force sym bad

private theorem book5 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824619813260897999285634818216905503850429407027302187921058227627506139176831206916778751181069559208359687255278287281192960 [(10, 20), (10, 65), (12, 144), (18, 68), (20, 65), (33, 132), (36, 192), (48, 72), (48, 129), (72, 129), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c5 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 10) (decode 8 65) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book5.force sym bad

private theorem book6 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824620128792163620012624350147458625800488758105854265808355144583251162712481184367334093494743652629777024422391343575203840 [(10, 20), (12, 144), (18, 65), (33, 68), (33, 130), (36, 192), (48, 72), (48, 132), (68, 130), (72, 132), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c6 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 33) (decode 8 68) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 68) (decode 8 130) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book6.force sym bad

private theorem book7 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824619813260897999285634818216905503850429407027302187921058017080156261814655531198958936903352049001892267545741259305910272 [(10, 20), (12, 144), (18, 65), (33, 72), (33, 132), (36, 192), (48, 68), (48, 129), (68, 129), (72, 132), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c7 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 68) (decode 8 129) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book7.force sym bad

private theorem book8 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824619811054385652287543982329279258242387033942836788774993003675051831176895111995115142664153138728336991660570091848728576 [(10, 20), (12, 144), (18, 65), (33, 72), (33, 132), (36, 192), (48, 68), (48, 130), (68, 130), (72, 132), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c8 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 33) (decode 8 72) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 68) (decode 8 130) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book8.force sym bad

private theorem book9 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824620289867564950873255369944174555187581993271828398170560034184435296492573670754545996099161934148261186025228589112229888 [(10, 20), (12, 144), (18, 65), (33, 80), (33, 130), (36, 192), (48, 68), (48, 129), (68, 129), (72, 132), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c9 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 68) (decode 8 129) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book9.force sym bad

private theorem book10 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824620128792163620012624350147458625800488758105854260507813950325231200087020215364592726444667766923985893759146795791810560 [(10, 20), (12, 144), (18, 65), (33, 80), (33, 130), (36, 192), (48, 72), (48, 132), (68, 129), (72, 132), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c10 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 68) (decode 8 129) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book10.force sym bad

private theorem book11 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824619811054385652287543982329279258242387033942836783474452125276773848098562703520442646192998404786766318943085250903801856 [(10, 20), (12, 144), (18, 65), (33, 80), (33, 132), (36, 192), (48, 68), (48, 130), (68, 130), (72, 129), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c11 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 68) (decode 8 130) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 132) := by
  simpa only [forces,or_false] using book11.force sym bad

private theorem book12 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824620128792163620012624350147458625800488758105854260507814055534829484253280815986266895151422663251646759236826445471809536 [(10, 20), (12, 144), (18, 68), (33, 80), (33, 130), (36, 192), (48, 65), (48, 132), (65, 132), (72, 129), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c12 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 65) (decode 8 132) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book12.force sym bad

private theorem book13 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824620289867564950873255369944174555187581993271828398170559928795211469066487813394946877257896455657415317148766127811198976 [(10, 20), (12, 144), (18, 68), (33, 80), (33, 130), (36, 192), (48, 72), (48, 129), (65, 132), (72, 129), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c13 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 65) (decode 8 132) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book13.force sym bad

private theorem book14 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824619813260897999285634818216905503850429407027302182620517033292654451310237265364687321590931836569475725951793957059952640 [(10, 20), (12, 144), (18, 68), (33, 80), (33, 132), (36, 192), (48, 72), (48, 129), (65, 130), (72, 129), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c14 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 20) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 65) (decode 8 130) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 132) := by
  simpa only [forces,or_false] using book14.force sym bad

private theorem book15 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824620135411700661006896857810337362624615877359250463246550184721431428501330908752851295779962677053476769490993058618015744 [(10, 33), (10, 68), (12, 144), (18, 65), (20, 129), (33, 68), (36, 192), (48, 72), (48, 132), (72, 132), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c15 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 33) ∨ P (decode 8 10) (decode 8 68) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 68) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book15.force sym bad

private theorem book16 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824620128792163620012624350147458625800488758105854265808355144506118136588049651141319913062365946232810941835479556246470656 [(10, 33), (10, 68), (12, 144), (18, 65), (20, 130), (33, 68), (36, 192), (48, 72), (48, 132), (72, 132), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c16 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 33) ∨ P (decode 8 10) (decode 8 68) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 20) (decode 8 130) ∨ P (decode 8 33) (decode 8 68) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book16.force sym bad

private theorem book17 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824620294280589644869437041719427046403666739440759191162148866659491169018202006933478037095106162592614524545414588914466816 [(10, 33), (10, 80), (12, 144), (18, 65), (20, 129), (33, 80), (36, 192), (48, 68), (48, 130), (68, 130), (72, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c17 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 33) ∨ P (decode 8 10) (decode 8 80) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 68) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 68) (decode 8 130) ∨ P (decode 8 72) (decode 8 132) := by
  simpa only [forces,or_false] using book17.force sym bad

private theorem book18 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824620135411700661006896857810337362624615877359250452645467796205391503250408970747368561679810905641894508164503963051229184 [(10, 33), (10, 80), (12, 144), (18, 65), (20, 129), (33, 80), (36, 192), (48, 72), (48, 132), (68, 130), (72, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c18 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 33) ∨ P (decode 8 10) (decode 8 80) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 132) ∨ P (decode 8 68) (decode 8 130) ∨ P (decode 8 72) (decode 8 132) := by
  simpa only [forces,or_false] using book18.force sym bad

private theorem book19 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824620289867564950873255369944174555187581993271828392870018839772199498432132728745886954499718198455767047917053910181740544 [(10, 33), (10, 80), (12, 144), (18, 68), (20, 65), (20, 130), (33, 80), (36, 192), (48, 129), (65, 130), (72, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c19 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 33) ∨ P (decode 8 10) (decode 8 80) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 20) (decode 8 130) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 65) (decode 8 130) ∨ P (decode 8 72) (decode 8 132) := by
  simpa only [forces,or_false] using book19.force sym bad

private theorem book20 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824620294280589644869437041719427046403666739440759191162148866582508793335419754045795915608887341665535237374507669648310272 [(10, 33), (10, 80), (12, 144), (18, 68), (20, 129), (33, 80), (36, 192), (48, 65), (48, 130), (65, 130), (72, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c20 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 33) ∨ P (decode 8 10) (decode 8 80) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 65) (decode 8 130) ∨ P (decode 8 72) (decode 8 132) := by
  simpa only [forces,or_false] using book20.force sym bad

private theorem book21 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824620294280589644869437041719427046403666739440759191162148761270267341592116149573878918253840684101768655668952127613435904 [(10, 33), (10, 80), (12, 144), (18, 68), (20, 129), (33, 80), (36, 192), (48, 72), (48, 130), (65, 132), (72, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c21 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 33) ∨ P (decode 8 10) (decode 8 80) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 65) (decode 8 132) ∨ P (decode 8 72) (decode 8 130) := by
  simpa only [forces,or_false] using book21.force sym bad

private theorem book22 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824619326882533510992183421844434507677660597123000633295584558473923007609290939893543022829521991427047134783591780527898624 [(10, 33), (10, 132), (12, 144), (18, 68), (20, 65), (33, 132), (36, 192), (48, 72), (48, 130), (72, 130), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c22 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 33) ∨ P (decode 8 10) (decode 8 132) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 65) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 72) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 72) (decode 8 130) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book22.force sym bad

private theorem book23 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824619326882533510992183421844434507677660597123000633295584347849440104122683730949709028119428676299513971372480696458149888 [(10, 33), (10, 132), (12, 144), (18, 68), (20, 72), (33, 132), (36, 192), (48, 65), (48, 130), (65, 130), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c23 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 33) ∨ P (decode 8 10) (decode 8 132) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 48) (decode 8 130) ∨ P (decode 8 65) (decode 8 130) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book23.force sym bad

private theorem book24 : clauseBook blocks 7 104748499452676539840433160977260318399291008128521245584385072773067307661734277823147735400751037741220612947363123207195376102793360810633254200672256 [(10, 36), (10, 192), (12, 144), (18, 65), (20, 72), (33, 80), (33, 132), (36, 192), (48, 129), (68, 130), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c24 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 36) ∨ P (decode 8 10) (decode 8 192) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 65) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 33) (decode 8 80) ∨ P (decode 8 33) (decode 8 132) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 129) ∨ P (decode 8 68) (decode 8 130) ∨ P (decode 8 80) (decode 8 132) := by
  simpa only [forces,or_false] using book24.force sym bad

private theorem book25 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824620135411700661006896857810337362688273251619703153442439112535546079822710797868529491943835464831475565973994217685385216 [(10, 48), (10, 65), (12, 33), (12, 144), (18, 68), (20, 129), (33, 144), (36, 192), (48, 65), (72, 132), (80, 130)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c25 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 48) ∨ P (decode 8 10) (decode 8 65) ∨ P (decode 8 12) (decode 8 33) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 144) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 130) := by
  simpa only [forces,or_false] using book25.force sym bad

private theorem book26 : clauseBook blocks 7 989321605892418136242114832578041436680365829565824620128792163620012624350147458625800488758105854265808355144557439720376571152954937601393860612619085550930277939948814336 [(10, 48), (10, 65), (12, 144), (18, 68), (20, 33), (20, 130), (33, 130), (36, 192), (48, 65), (72, 132), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c26 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 48) ∨ P (decode 8 10) (decode 8 65) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 130) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book26.force sym bad

private theorem book27 : clauseBook blocks 7 741991204419313602181612311558394246645234480464612780378326237254545276932998165951280372215553886727183218283862614595453442913904604850018347947799362123642790583554015232 [(10, 48), (10, 65), (12, 144), (18, 68), (20, 33), (20, 192), (33, 192), (36, 130), (48, 65), (72, 129), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c27 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 48) ∨ P (decode 8 10) (decode 8 65) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 192) ∨ P (decode 8 33) (decode 8 192) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 132) := by
  simpa only [forces,or_false] using book27.force sym bad

private theorem book28 : clauseBook blocks 7 741991204419313602181612311558394246645234480464612780217250835923684645913201450021893278980387912589520472305289991158896932312024007870556827497829826984025295359179751424 [(10, 48), (10, 65), (12, 144), (18, 68), (20, 33), (20, 192), (33, 192), (36, 130), (48, 65), (72, 132), (80, 129)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c28 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 48) ∨ P (decode 8 10) (decode 8 65) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 33) ∨ P (decode 8 20) (decode 8 192) ∨ P (decode 8 33) (decode 8 192) ∨ P (decode 8 36) (decode 8 130) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 72) (decode 8 132) ∨ P (decode 8 80) (decode 8 129) := by
  simpa only [forces,or_false] using book28.force sym bad

private theorem book29 : clauseBook blocks 7 1236652007365522670302617353597688626715497178667036460205821917341197415478665435650310876517158700878051113778583137242573868038338096532830272512513795327898222432918437888 [(10, 48), (10, 65), (12, 144), (18, 68), (20, 72), (20, 129), (33, 130), (36, 192), (48, 65), (72, 129), (80, 132)] := by
  refine ⟨⟨?_,?_,?_,?_,by simp,?_⟩,?_⟩ <;> decide +kernel
theorem c29 {P : Block → Block → Prop} (sym : ∀ ⦃a b⦄, P a b → P b a) (bad : BlocksAll (sys blocks) P) : P (decode 8 10) (decode 8 48) ∨ P (decode 8 10) (decode 8 65) ∨ P (decode 8 12) (decode 8 144) ∨ P (decode 8 18) (decode 8 68) ∨ P (decode 8 20) (decode 8 72) ∨ P (decode 8 20) (decode 8 129) ∨ P (decode 8 33) (decode 8 130) ∨ P (decode 8 36) (decode 8 192) ∨ P (decode 8 48) (decode 8 65) ∨ P (decode 8 72) (decode 8 129) ∨ P (decode 8 80) (decode 8 132) := by
  simpa only [forces,or_false] using book29.force sym bad
end EFL13M33Three.Vacancy.G60

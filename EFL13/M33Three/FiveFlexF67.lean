module
public import EFL13.M33Three.FiveFlexEither

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.F67
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def input : List Nat := [7, 9, 17, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 24, 40, 72, 136, 48, 80, 144, 96, 160, 192]
def tags : Pages := [([3, 12, 48, 192],317), ([3, 12, 80, 160],215), ([3, 12, 144, 96],490), ([3, 20, 40, 192],177), ([3, 20, 72, 160],15), ([3, 20, 136, 96],190), ([3, 36, 24, 192],396), ([3, 36, 72, 144],105), ([3, 36, 136, 80],485), ([3, 68, 24, 160],216), ([3, 68, 40, 144],387), ([3, 68, 136, 48],347), ([3, 132, 24, 96],340), ([3, 132, 40, 80],306), ([3, 132, 72, 48],102), ([5, 10, 48, 192],215), ([5, 10, 80, 160],490), ([5, 10, 144, 96],317), ([5, 18, 40, 192],190), ([5, 18, 72, 160],177), ([5, 18, 136, 96],15), ([5, 34, 24, 192],105), ([5, 34, 72, 144],485), ([5, 34, 136, 80],396), ([5, 66, 24, 160],347), ([5, 66, 40, 144],216), ([5, 66, 136, 48],387), ([5, 130, 24, 96],306), ([5, 130, 40, 80],102), ([5, 130, 72, 48],340), ([9, 6, 48, 192],490), ([9, 6, 80, 160],317), ([9, 6, 144, 96],215), ([9, 18, 36, 192],216), ([9, 18, 68, 160],340), ([9, 18, 132, 96],396), ([9, 34, 20, 192],306), ([9, 34, 68, 144],177), ([9, 34, 132, 80],387), ([9, 66, 20, 160],105), ([9, 66, 36, 144],102), ([9, 66, 132, 48],15), ([9, 130, 20, 96],347), ([9, 130, 36, 80],190), ([9, 130, 68, 48],485), ([17, 6, 40, 192],15), ([17, 6, 72, 160],190), ([17, 6, 136, 96],177), ([17, 10, 36, 192],340), ([17, 10, 68, 160],396), ([17, 10, 132, 96],216), ([17, 34, 12, 192],347), ([17, 34, 68, 136],102), ([17, 34, 132, 72],317), ([17, 66, 12, 160],306), ([17, 66, 36, 136],215), ([17, 66, 132, 40],485), ([17, 130, 12, 96],105), ([17, 130, 36, 72],387), ([17, 130, 68, 40],490), ([33, 6, 24, 192],485), ([33, 6, 72, 144],396), ([33, 6, 136, 80],105), ([33, 10, 20, 192],387), ([33, 10, 68, 144],306), ([33, 10, 132, 80],177), ([33, 18, 12, 192],102), ([33, 18, 68, 136],317), ([33, 18, 132, 72],347), ([33, 66, 12, 144],190), ([33, 66, 20, 136],340), ([33, 66, 132, 24],490), ([33, 130, 12, 80],216), ([33, 130, 20, 72],215), ([33, 130, 68, 24],15), ([65, 6, 24, 160],387), ([65, 6, 40, 144],347), ([65, 6, 136, 48],216), ([65, 10, 20, 160],102), ([65, 10, 36, 144],15), ([65, 10, 132, 48],105), ([65, 18, 12, 160],485), ([65, 18, 36, 136],306), ([65, 18, 132, 40],215), ([65, 34, 12, 144],340), ([65, 34, 20, 136],490), ([65, 34, 132, 24],190), ([65, 130, 12, 48],177), ([65, 130, 20, 40],396), ([65, 130, 36, 24],317), ([129, 6, 24, 96],102), ([129, 6, 40, 80],340), ([129, 6, 72, 48],306), ([129, 10, 20, 96],485), ([129, 10, 36, 80],347), ([129, 10, 68, 48],190), ([129, 18, 12, 96],387), ([129, 18, 36, 72],490), ([129, 18, 68, 40],105), ([129, 34, 12, 80],15), ([129, 34, 20, 72],216), ([129, 34, 68, 24],215), ([129, 66, 12, 48],396), ([129, 66, 20, 40],317), ([129, 66, 36, 24],177)]

theorem checked : indexOK tags := by
  constructor <;> decide +kernel

theorem p0 : EitherPage (sys input) 2 tags 0 := by
  apply eitherPage 7 3121748550316014412741134024280821480859242797357176713083052935848297360554284549731326944158448476958350477618040467535243427219494823543177216 (fun i => if i.val = 0 then {(0,4), (2,5), (1,6)} else {(1,4), (0,5), (2,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold eitherCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p1 : EitherPage (sys input) 2 tags 1 := by
  apply eitherPage 7 989321605892418136242010084078588760140525462948923324003032527818807827130437877356365124055199947672410652482411791219873089315679063330023618541905482690060929509770657792 (fun i => if i.val = 0 then {(0,4), (1,5), (2,6)} else {(1,4), (2,5), (0,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold eitherCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p2 : EitherPage (sys input) 2 tags 2 := by
  apply eitherPage 7 12486994201264024378924237838662320605155534617943512303828171873382328048174758256465393600153007917450495407311537609433269112502455187074449408 (fun i => if i.val = 0 then {(0,4), (1,5), (2,6)} else {(2,4), (0,5), (1,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold eitherCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p3 : EitherPage (sys input) 2 tags 3 := by
  apply eitherPage 7 247330401473104534060502521025890687135763333563977018364900080930050314757568729717757143558434552261943887670849678317751629993428223970022286564353406204141367088308551680 (fun i => if i.val = 0 then {(1,4), (0,5), (2,6)} else {(2,4), (1,5), (0,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold eitherCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p4 : EitherPage (sys input) 2 tags 4 := by
  apply eitherPage 7 989321605892418136242010084081710508690841455180304921073641589091122729255495526502644578565539582545192168946345016396401319983169602270900146317077154296601786738102239232 (fun i => if i.val = 0 then {(1,4), (2,5), (0,6)} else {(2,4), (0,5), (1,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold eitherCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p5 : EitherPage (sys input) 2 tags 5 := by
  apply eitherPage 7 247330401473104534060502521032134184236395373480136077593541271664619063706868057469563378515630406813574561444227560517754856140632828468810739753799597969454193688467996672 (fun i => if i.val = 0 then {(0,4), (1,5), (2,6)} else {(1,4), (2,5), (0,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold eitherCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p6 : EitherPage (sys input) 2 tags 6 := by
  apply eitherPage 7 1236652007365522670302512605107601195826604733290885411982590181168342255879132810174126526122067032825997915556243539280958561017518026692509879330731388151082121155775037440 (fun i => if i.val = 0 then {(1,3), (2,4), (0,5)} else {(2,3), (0,4), (1,5)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold eitherCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p7 : EitherPage (sys input) 2 tags 7 := by
  apply eitherPage 7 494660802946209068121005042039294380070262709293104440459298619361971529499126931770274540692690197795190966266948728854536847205859102147835551136037602326247406996769734656 (fun i => if i.val = 0 then {(0,4), (2,5), (1,6)} else {(2,4), (1,5), (0,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold eitherCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p8 : EitherPage (sys input) 2 tags 8 := by
  apply eitherPage 7 989321605892418136242010084094197502892105357561757329141449797117125962080232482056495884402157807023035916719544004246569928354348506085925344670484802900616600351628328960 (fun i => if i.val = 0 then {(1,3), (2,4), (0,5)} else {(2,3), (0,4), (1,5)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold eitherCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem result : EitherAtlas (sys input) 2 := by
  apply assembleEither tags (by decide +kernel) (by decide +kernel) checked
  intro k h
  obtain ⟨i,hi,bit⟩ := h
  have bound : ∀ i ∈ tags, i.2 < 2^9 := by decide +kernel
  have le := below (bound _ hi) bit
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6
  · exact p7
  · exact p8
end EFL13M33Three.Vacancy.Flex.F67

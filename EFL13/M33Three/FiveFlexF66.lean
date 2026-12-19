module
public import EFL13.M33Three.FiveFlexBonus

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.F66
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def input : List Nat := [7, 56, 9, 17, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 72, 136, 80, 144, 96, 160, 192]
def tags : Pages := [([3, 12, 48, 192],1019855), ([3, 12, 80, 160],322101), ([3, 12, 144, 96],603626), ([3, 20, 40, 192],130293), ([3, 20, 72, 160],1021738), ([3, 20, 136, 96],936857), ([3, 36, 24, 192],1012542), ([3, 36, 72, 144],319957), ([3, 36, 136, 80],693963), ([3, 68, 24, 160],752574), ([3, 68, 40, 144],524021), ([3, 68, 136, 48],912879), ([3, 132, 24, 96],523131), ([3, 132, 40, 80],769533), ([3, 132, 72, 48],913359), ([5, 10, 48, 192],622515), ([5, 10, 80, 160],362868), ([5, 10, 144, 96],212046), ([5, 18, 40, 192],964590), ([5, 18, 72, 160],741081), ([5, 18, 136, 96],383285), ([5, 34, 24, 192],511965), ([5, 34, 72, 144],586291), ([5, 34, 136, 80],929998), ([5, 66, 24, 160],980957), ([5, 66, 40, 144],909183), ([5, 66, 136, 48],736243), ([5, 130, 24, 96],976863), ([5, 130, 40, 80],1048558), ([5, 130, 72, 48],474295), ([9, 6, 48, 192],524156), ([9, 6, 80, 160],91399), ([9, 6, 144, 96],665826), ([9, 18, 36, 192],144172), ([9, 18, 68, 160],610450), ([9, 18, 132, 96],141586), ([9, 34, 20, 192],50260), ([9, 34, 68, 144],136353), ([9, 34, 132, 80],80097), ([9, 66, 20, 160],25481), ([9, 66, 36, 144],624198), ([9, 66, 132, 48],1044634), ([9, 130, 20, 96],426889), ([9, 130, 36, 80],314466), ([9, 130, 68, 48],675363), ([17, 6, 40, 192],1039259), ([17, 6, 72, 160],810218), ([17, 6, 136, 96],231221), ([17, 10, 36, 192],594194), ([17, 10, 68, 160],141626), ([17, 10, 132, 96],389672), ([17, 34, 12, 192],295817), ([17, 34, 68, 136],625860), ([17, 34, 132, 72],1103), ([17, 66, 12, 160],169556), ([17, 66, 36, 136],534705), ([17, 66, 132, 40],48678), ([17, 130, 12, 96],17500), ([17, 130, 36, 72],77989), ([17, 130, 68, 40],1000570), ([33, 6, 24, 192],982247), ([33, 6, 72, 144],426813), ([33, 6, 136, 80],554714), ([33, 10, 20, 192],15521), ([33, 10, 68, 144],318020), ([33, 10, 132, 80],230740), ([33, 18, 12, 192],820422), ([33, 18, 68, 136],25865), ([33, 18, 132, 72],560009), ([33, 66, 12, 144],22888), ([33, 66, 20, 136],593939), ([33, 66, 132, 24],740922), ([33, 130, 12, 80],242438), ([33, 130, 20, 72],403474), ([33, 130, 68, 24],368440), ([65, 6, 24, 160],1031407), ([65, 6, 40, 144],1044379), ([65, 6, 136, 48],524158), ([65, 10, 20, 160],630982), ([65, 10, 36, 144],329099), ([65, 10, 132, 48],922965), ([65, 18, 12, 160],138337), ([65, 18, 36, 136],42012), ([65, 18, 132, 40],410199), ([65, 34, 12, 144],671890), ([65, 34, 20, 136],482088), ([65, 34, 132, 24],791986), ([65, 130, 12, 48],652025), ([65, 130, 20, 40],568205), ([65, 130, 36, 24],125381), ([129, 6, 24, 96],917239), ([129, 6, 40, 80],1006523), ([129, 6, 72, 48],786300), ([129, 10, 20, 96],577094), ([129, 10, 36, 80],936585), ([129, 10, 68, 48],430814), ([129, 18, 12, 96],602276), ([129, 18, 36, 72],247120), ([129, 18, 68, 40],538069), ([129, 34, 12, 80],67859), ([129, 34, 20, 72],13116), ([129, 34, 68, 24],668231), ([129, 66, 12, 48],321965), ([129, 66, 20, 40],483690), ([129, 66, 36, 24],101865)]

theorem checked : indexOK tags := by
  constructor <;> decide +kernel

theorem p0 : PlusPage (sys input) 3 tags 0 := by
  apply plusPage 7 3121748550316014412742456455532260193638006164282583226725561375107613395793675499164999898487461872613698512434632882427425025820335323813511168 (fun i => if i.val = 0 then {(0,2), (1,3), (2,4)} else if i.val = 1 then {(1,2), (3,4), (4,5)} else {(5,3), (2,5), (0,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p1 : PlusPage (sys input) 3 tags 1 := by
  apply plusPage 7 6243497100632039916159060221571746883709625098731138275428784107860152680922406477736942655750588114080819418237837906632274105533172638214520832 (fun i => if i.val = 0 then {(0,1), (4,2), (1,5)} else if i.val = 1 then {(5,1), (0,2), (2,3)} else {(1,3), (3,5), (2,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p2 : PlusPage (sys input) 3 tags 2 := by
  apply plusPage 7 247330401473104534060502521029012435686079347976716828810543043259123559526434852201010680818737428154282336825723464197623137251683006485150375221476558334386667131959771136 (fun i => if i.val = 0 then {(1,0), (2,1), (0,3)} else if i.val = 1 then {(4,0), (5,1), (1,5)} else {(2,3), (3,5), (0,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p3 : PlusPage (sys input) 3 tags 3 := by
  apply plusPage 7 247330401473104534060502521025890687135763333563977018523768969913912854941477819401536194420516060995160027336369953533621078216123772458398952919089305568920913808568877056 (fun i => if i.val = 0 then {(0,2), (2,3), (1,6)} else if i.val = 1 then {(1,2), (2,4), (0,5)} else {(5,3), (3,4), (4,5)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p4 : PlusPage (sys input) 3 tags 4 := by
  apply plusPage 7 494660802946209068121005042051781374271526678218632150996465315404162634495272835220388990710368772449593056829101441921567140940730083930836090586693690573917302064678961152 (fun i => if i.val = 0 then {(0,1), (1,3), (2,6)} else if i.val = 1 then {(2,1), (1,4), (0,5)} else {(5,3), (3,4), (4,5)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p5 : PlusPage (sys input) 3 tags 5 := by
  apply plusPage 7 494660802946209068121005042039294380070262709293105762087379563767445228602956384882590619975676928116313850166274492682436972780418073136555358214636152861558727694178320384 (fun i => if i.val = 0 then {(2,0), (0,3), (1,5)} else if i.val = 1 then {(4,0), (5,3), (0,4)} else {(3,4), (2,5), (1,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p6 : PlusPage (sys input) 3 tags 6 := by
  apply plusPage 7 247330401473104534060502521019647190035131404554607706477327668374987783180839622620547401589954031998832717167560350464988921326764184583899286928753681071186147243599069184 (fun i => if i.val = 0 then {(1,0), (5,2), (0,3)} else if i.val = 1 then {(4,0), (1,2), (2,5)} else {(2,3), (3,5), (0,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p7 : PlusPage (sys input) 3 tags 7 := by
  apply plusPage 7 6243497100632039916159060221571746883709625098731138275427789461387333109404942778045798905453373509299139044729720573347337137628407759378579456 (fun i => if i.val = 0 then {(1,0), (0,2), (2,3)} else if i.val = 1 then {(4,0), (5,3), (3,5)} else {(1,2), (2,5), (0,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p8 : PlusPage (sys input) 3 tags 8 := by
  apply plusPage 7 989321605892418136242010084084832257241157380867613860371906613747950473251423072359341733145529774802654937855447913291205175839330622317084483133230636395105687419712700416 (fun i => if i.val = 0 then {(2,1), (5,3), (1,4)} else if i.val = 1 then {(4,1), (3,4), (0,5)} else {(2,3), (1,5), (0,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p9 : PlusPage (sys input) 3 tags 9 := by
  apply plusPage 7 1236652007365522670302512605101357698725972759918800993999958965879078679492173035202132540850797012173717924543198626591076072762096190334350192220972505328025740438853910528 (fun i => if i.val = 0 then {(2,1), (0,2), (1,5)} else if i.val = 1 then {(4,1), (0,4), (3,5)} else {(1,2), (5,4), (2,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p10 : PlusPage (sys input) 3 tags 10 := by
  apply plusPage 7 741991204419313602181507563062063318655710094988413643627915489625677555670078388514766626800449762953801404109101141468083756580502180835575663245471598503541405149000892416 (fun i => if i.val = 0 then {(0,1), (1,3), (5,4)} else if i.val = 1 then {(4,1), (3,3), (2,5)} else {(0,4), (1,5), (2,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p11 : PlusPage (sys input) 3 tags 11 := by
  apply plusPage 7 741991204419313602181507563058941570105394102757032046550686891312368381037357860631664537140565961247041852881456386748533539986904246692658182400120080686671902573481426944 (fun i => if i.val = 0 then {(4,1), (0,3), (2,5)} else if i.val = 1 then {(5,1), (2,4), (1,6)} else {(3,3), (1,4), (0,5)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p12 : PlusPage (sys input) 3 tags 12 := by
  apply plusPage 7 494660802946209068121005042042416128620578745887201143289576606624777669379496059458912813857562133665319641844798266851292616567340941840779628284161770452407538032660447232 (fun i => if i.val = 0 then {(0,1), (4,2), (1,5)} else if i.val = 1 then {(2,1), (0,2), (5,3)} else {(1,3), (3,5), (2,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p13 : PlusPage (sys input) 3 tags 13 := by
  apply plusPage 7 494660802946209068121005042048659625721210730349964999126336883997881612118632769428043685213451515103581400394551452365603562641588054519039936417442122472465233785149980672 (fun i => if i.val = 0 then {(4,0), (0,3), (2,5)} else if i.val = 1 then {(5,0), (2,3), (1,4)} else {(0,4), (3,5), (1,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p14 : PlusPage (sys input) 3 tags 14 := by
  apply plusPage 7 494660802946209068121005042042416128620578690433807261044756946023202760049660373245996313620937655567861041710472347907726431837115269365773832127442924631569894254332346368 (fun i => if i.val = 0 then {(1,0), (2,1), (0,2)} else if i.val = 1 then {(2,0), (0,5), (1,6)} else {(4,1), (5,2), (3,5)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p15 : PlusPage (sys input) 3 tags 15 := by
  apply plusPage 7 247330401473104534060502521019647190035131371282572038081942063434760746210652052550336083609398494882136802280955960714247211234025518320342012812933536531538864735803932672 (fun i => if i.val = 0 then {(0,1), (1,2), (2,3)} else if i.val = 1 then {(4,1), (5,3), (3,5)} else {(0,2), (2,5), (1,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p16 : PlusPage (sys input) 3 tags 16 := by
  apply plusPage 7 741991204419313602181507563065185067206026076129117126383316125719972454425472884472790466923540212814159035226215076293885104334171706848558319003315868900904220578749087744 (fun i => if i.val = 0 then {(4,1), (2,3), (0,4)} else if i.val = 1 then {(5,1), (0,5), (1,6)} else {(3,3), (2,4), (1,5)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p17 : PlusPage (sys input) 3 tags 17 := by
  apply plusPage 7 247330401473104534060502521019647190035131404554608367054168063275429867874834527773840388801630956961016320717089662443723692464661177444972831118266679131233122604854280192 (fun i => if i.val = 0 then {(1,0), (0,1), (2,6)} else if i.val = 1 then {(2,0), (1,2), (0,5)} else {(5,1), (4,2), (3,5)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p18 : PlusPage (sys input) 3 tags 18 := by
  apply plusPage 7 247330401473104534060502521019647190035131371282571376710757223615005960597111698978147344764077616435427097434420136347510211898226259600808387545940621956096788197332221952 (fun i => if i.val = 0 then {(0,1), (1,2), (2,5)} else if i.val = 1 then {(5,1), (1,4), (2,6)} else {(0,2), (3,4), (4,5)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem p19 : PlusPage (sys input) 3 tags 19 := by
  apply plusPage 7 6243497100631995553444615665392722341118269429500418639044997328047310854905846126351532123433415517319011375622786075842115195660496996086579200 (fun i => if i.val = 0 then {(0,2), (1,3), (2,4)} else if i.val = 1 then {(1,2), (5,4), (0,5)} else {(3,3), (4,5), (2,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem result : PlusAtlas (sys input) 3 := by
  apply assemblePlus tags (by decide +kernel) (by decide +kernel) checked
  intro k h
  obtain ⟨i,hi,bit⟩ := h
  have bound : ∀ i ∈ tags, i.2 < 2^20 := by decide +kernel
  have le := below (bound _ hi) bit
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6
  · exact p7
  · exact p8
  · exact p9
  · exact p10
  · exact p11
  · exact p12
  · exact p13
  · exact p14
  · exact p15
  · exact p16
  · exact p17
  · exact p18
  · exact p19
end EFL13M33Three.Vacancy.Flex.F66

module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY2G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY2G12
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY2End
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y2
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_5_0_17 : part kit data 2 1 1 [5, 72, 144] (win p32_5 0 17) 296709877379422146875000376813296307743001965084607 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_5_17_33 : part kit data 2 1 1 [5, 72, 144] (win p32_5 17 16) 21471982603818364991044876077570594265199341436923 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_5_33_39 : part kit data 2 1 1 [5, 72, 144] (win p32_5 33 6) 79346587287626890577856431845681953461625239681849 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_5Join_17_39 : part kit data 2 1 1 [5, 72, 144] (win p32_5 17 22) 92049559414094986266345391714217831347356999090171 = true :=
  splitPart (i:=17) (n:=16) (m:=6) block3211_5_17_33 block3211_5_33_39 (by decide +kernel)
theorem block3211_5Join_0_39 : part kit data 2 1 1 [5, 72, 144] (win p32_5 0 39) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=22) block3211_5_0_17 block3211_5Join_17_39 (by decide +kernel)
theorem head3211_5 : [[5, 72, 144]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_5) (n:=39) (by decide +kernel) block3211_5Join_0_39) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_5Unit : (win reps3 5 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 5 1 = [[5, 72, 144]] by decide +kernel]
  exact head3211_5
theorem block3211_6_0_17 : part kit data 2 1 1 [5, 72, 258] (win p32_6 0 17) 79781811277342397082750451870923805032675834593279 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_6_17_34 : part kit data 2 1 1 [5, 72, 258] (win p32_6 17 17) 51182437484498908499182085803370446806046052986495 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_6_34_40 : part kit data 2 1 1 [5, 72, 258] (win p32_6 34 6) 342585118796276111777034699350021798572672636378171 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_6Join_17_40 : part kit data 2 1 1 [5, 72, 258] (win p32_6 17 23) 344076500001734207191910587876947343607468539739775 = true :=
  splitPart (i:=17) (n:=17) (m:=6) block3211_6_17_34 block3211_6_34_40 (by decide +kernel)
theorem block3211_6Join_0_40 : part kit data 2 1 1 [5, 72, 258] (win p32_6 0 40) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=23) block3211_6_0_17 block3211_6Join_17_40 (by decide +kernel)
theorem head3211_6 : [[5, 72, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_6) (n:=40) (by decide +kernel) block3211_6Join_0_40) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_6Unit : (win reps3 6 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 6 1 = [[5, 72, 258]] by decide +kernel]
  exact head3211_6
theorem block3211_7_0_18 : part kit data 2 1 1 [5, 80, 160] (win p32_7 0 18) 280986331642526000382050367468993958140056577244671 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_7_18_35 : part kit data 2 1 1 [5, 80, 160] (win p32_7 18 17) 270583355712983754070688893392037229604263611334267 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_7_35_43 : part kit data 2 1 1 [5, 80, 160] (win p32_7 35 8) 9646999919030334437852843053680940504878810922565 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_7Join_18_43 : part kit data 2 1 1 [5, 80, 160] (win p32_7 18 25) 280230350056825047262013719639701301032549079580287 = true :=
  splitPart (i:=18) (n:=17) (m:=8) block3211_7_18_35 block3211_7_35_43 (by decide +kernel)
theorem block3211_7Join_0_43 : part kit data 2 1 1 [5, 80, 160] (win p32_7 0 43) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=25) block3211_7_0_18 block3211_7Join_18_43 (by decide +kernel)
theorem head3211_7 : [[5, 80, 160]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_7) (n:=43) (by decide +kernel) block3211_7Join_0_43) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_7Unit : (win reps3 7 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 7 1 = [[5, 80, 160]] by decide +kernel]
  exact head3211_7
theorem block3211_8_0_18 : part kit data 2 1 1 [5, 80, 258] (win p32_8 0 18) 57388368701141356172894240025885086597013783441375 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_8_18_35 : part kit data 2 1 1 [5, 80, 258] (win p32_8 18 17) 82915910091401209195811364508953219080900994398973 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_8_35_37 : part kit data 2 1 1 [5, 80, 258] (win p32_8 35 2) 280699775304224019097431078219721801092415103327299 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_8Join_18_37 : part kit data 2 1 1 [5, 80, 258] (win p32_8 18 19) 363524224458934569490928766186958456530965693726463 = true :=
  splitPart (i:=18) (n:=17) (m:=2) block3211_8_18_35 block3211_8_35_37 (by decide +kernel)
theorem block3211_8Join_0_37 : part kit data 2 1 1 [5, 80, 258] (win p32_8 0 37) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=19) block3211_8_0_18 block3211_8Join_18_37 (by decide +kernel)
theorem head3211_8 : [[5, 80, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_8) (n:=37) (by decide +kernel) block3211_8Join_0_37) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_8Unit : (win reps3 8 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 8 1 = [[5, 80, 258]] by decide +kernel]
  exact head3211_8
theorem block3211_9_0_18 : part kit data 2 1 1 [5, 80, 264] (win p32_9 0 18) 304872728694557058275253050202422760469962826972539 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_9_18_35 : part kit data 2 1 1 [5, 80, 264] (win p32_9 18 17) 209902814203038999368313943688912218038982398697053 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_9_35_40 : part kit data 2 1 1 [5, 80, 264] (win p32_9 35 5) 48051641474361617084930017131227584046148930883805 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_9Join_18_40 : part kit data 2 1 1 [5, 80, 264] (win p32_9 18 22) 257223568266628275714771839533500171477753174941405 = true :=
  splitPart (i:=18) (n:=17) (m:=5) block3211_9_18_35 block3211_9_35_40 (by decide +kernel)
theorem block3211_9Join_0_40 : part kit data 2 1 1 [5, 80, 264] (win p32_9 0 40) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=18) (m:=22) block3211_9_0_18 block3211_9Join_18_40 (by decide +kernel)
theorem head3211_9 : [[5, 80, 264]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_9) (n:=40) (by decide +kernel) block3211_9Join_0_40) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_9Unit : (win reps3 9 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 9 1 = [[5, 80, 264]] by decide +kernel]
  exact head3211_9

end EFL13M33Three.QuadNine.OddFour.Tables.Y2

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y2
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3211_10_0_17 : part kit data 2 1 1 [68, 129, 258] (win p32_10 0 17) 127269861189449081852370070551208770466063532933119 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_10_17_32 : part kit data 2 1 1 [68, 129, 258] (win p32_10 17 15) 11897548155979344036421238961821936705547832262673 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_10_32_41 : part kit data 2 1 1 [68, 129, 258] (win p32_10 32 9) 240868722102932809897443756747364947916014001079570 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_10Join_17_41 : part kit data 2 1 1 [68, 129, 258] (win p32_10 17 24) 252743434282066928829784884319386479525028293657875 = true :=
  splitPart (i:=17) (n:=15) (m:=9) block3211_10_17_32 block3211_10_32_41 (by decide +kernel)
theorem block3211_10Join_0_41 : part kit data 2 1 1 [68, 129, 258] (win p32_10 0 41) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=24) block3211_10_0_17 block3211_10Join_17_41 (by decide +kernel)
theorem head3211_10 : [[68, 129, 258]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_10) (n:=41) (by decide +kernel) block3211_10Join_0_41) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_10Unit : (win reps3 10 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 10 1 = [[68, 129, 258]] by decide +kernel]
  exact head3211_10
theorem block3211_11_0_17 : part kit data 2 1 1 [68, 144, 257] (win p32_11 0 17) 220732643634902090469816486546835861277839756093375 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_11_17_33 : part kit data 2 1 1 [68, 144, 257] (win p32_11 17 16) 168100652009170748965640747626012387190351151196893 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_11_33_38 : part kit data 2 1 1 [68, 144, 257] (win p32_11 33 5) 20388590104190325065670775468362190020394379973248 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen1 qtab2 qtab1 qtab1 (by decide +kernel)
theorem block3211_11Join_17_38 : part kit data 2 1 1 [68, 144, 257] (win p32_11 17 21) 187026313226374953478443884152478842616359334148829 = true :=
  splitPart (i:=17) (n:=16) (m:=5) block3211_11_17_33 block3211_11_33_38 (by decide +kernel)
theorem block3211_11Join_0_38 : part kit data 2 1 1 [68, 144, 257] (win p32_11 0 38) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=17) (m:=21) block3211_11_0_17 block3211_11Join_17_38 (by decide +kernel)
theorem head3211_11 : [[68, 144, 257]].all (rowCheck kit data bundle 3 2 1 1) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_11) (n:=38) (by decide +kernel) block3211_11Join_0_38) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3211_11Unit : (win reps3 11 1).all (rowCheck kit data bundle 3 2 1 1) = true := by
  rw [show win reps3 11 1 = [[68, 144, 257]] by decide +kernel]
  exact head3211_11

end EFL13M33Three.QuadNine.OddFour.Tables.Y2

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y2
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book3211Join_1_3 : (win reps3 1 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head3211_1Unit head3211_2Unit
theorem book3211Join_0_3 : (win reps3 0 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head3211_0Unit book3211Join_1_3
theorem book3211Join_4_6 : (win reps3 4 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=4) (n:=1) (m:=1) head3211_4Unit head3211_5Unit
theorem book3211Join_3_6 : (win reps3 3 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=3) (n:=1) (m:=2) head3211_3Unit book3211Join_4_6
theorem book3211Join_0_6 : (win reps3 0 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=3) (m:=3) book3211Join_0_3 book3211Join_3_6
theorem book3211Join_7_9 : (win reps3 7 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=7) (n:=1) (m:=1) head3211_7Unit head3211_8Unit
theorem book3211Join_6_9 : (win reps3 6 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=6) (n:=1) (m:=2) head3211_6Unit book3211Join_7_9
theorem book3211Join_10_12 : (win reps3 10 2).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=10) (n:=1) (m:=1) head3211_10Unit head3211_11Unit
theorem book3211Join_9_12 : (win reps3 9 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=9) (n:=1) (m:=2) head3211_9Unit book3211Join_10_12
theorem book3211Join_6_12 : (win reps3 6 6).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=6) (n:=3) (m:=3) book3211Join_6_9 book3211Join_9_12
theorem book3211Join_0_12 : (win reps3 0 12).all (rowCheck kit data bundle 3 2 1 1) = true :=
  splitAll (i:=0) (n:=6) (m:=6) book3211Join_0_6 book3211Join_6_12
theorem book3211 : (kit.heads 3).all (rowCheck kit data bundle 3 2 1 1) = true :=
  endAll (xs:=reps3) (n:=12) (by decide +kernel) book3211Join_0_12

end EFL13M33Three.QuadNine.OddFour.Tables.Y2

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y2
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_0_0_11 : part kit data 2 2 1 [5, 10] (win p22_0 0 11) 140744332323199674357493327152534381865323782522783 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0_11_22 : part kit data 2 2 1 [5, 10] (win p22_0 11 11) 233121058515791484274855212299672352890514979110519 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0_22_24 : part kit data 2 2 1 [5, 10] (win p22_0 22 2) 279028317720653041793443975378697932294886263305 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_0Join_11_24 : part kit data 2 2 1 [5, 10] (win p22_0 11 13) 233400086833512137316648656275051050822809865371263 = true :=
  splitPart (i:=11) (n:=11) (m:=2) block2221_0_11_22 block2221_0_22_24 (by decide +kernel)
theorem block2221_0Join_0_24 : part kit data 2 2 1 [5, 10] (win p22_0 0 24) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=11) (m:=13) block2221_0_0_11 block2221_0Join_11_24 (by decide +kernel)
theorem head2221_0 : [[5, 10]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_0) (n:=24) (by decide +kernel) block2221_0Join_0_24) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_0Unit : (win reps2 0 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 0 1 = [[5, 10]] by decide +kernel]
  exact head2221_0
theorem block2221_1_0_10 : part kit data 2 2 1 [5, 18] (win p22_1 0 10) 29688194107965193110952406465447807382438316861758 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1_10_21 : part kit data 2 2 1 [5, 18] (win p22_1 10 11) 341534648651552131161689618328142632135397929393911 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1_21_22 : part kit data 2 2 1 [5, 18] (win p22_1 21 1) 2923003666667258686313991842717652558160563537922 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_1Join_10_22 : part kit data 2 2 1 [5, 18] (win p22_1 10 12) 344457652318219389848003610168494489766105242935031 = true :=
  splitPart (i:=10) (n:=11) (m:=1) block2221_1_10_21 block2221_1_21_22 (by decide +kernel)
theorem block2221_1Join_0_22 : part kit data 2 2 1 [5, 18] (win p22_1 0 22) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=10) (m:=12) block2221_1_0_10 block2221_1Join_10_22 (by decide +kernel)
theorem head2221_1 : [[5, 18]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_1) (n:=22) (by decide +kernel) block2221_1Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_1Unit : (win reps2 1 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 1 1 = [[5, 18]] by decide +kernel]
  exact head2221_1
theorem block2221_2_0_10 : part kit data 2 2 1 [5, 72] (win p22_2 0 10) 55194637284955684475087650028409451424533926227183 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2_10_20 : part kit data 2 2 1 [5, 72] (win p22_2 10 10) 14945621910249754896028156975440639524702388116410 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2_20_23 : part kit data 2 2 1 [5, 72] (win p22_2 20 3) 304004182349363524468551049734155904047516594739250 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_2Join_10_23 : part kit data 2 2 1 [5, 72] (win p22_2 10 13) 318949804172500993432818959760704277663483098454970 = true :=
  splitPart (i:=10) (n:=10) (m:=3) block2221_2_10_20 block2221_2_20_23 (by decide +kernel)
theorem block2221_2Join_0_23 : part kit data 2 2 1 [5, 72] (win p22_2 0 23) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=10) (m:=13) block2221_2_0_10 block2221_2Join_10_23 (by decide +kernel)
theorem head2221_2 : [[5, 72]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_2) (n:=23) (by decide +kernel) block2221_2Join_0_23) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_2Unit : (win reps2 2 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 2 1 = [[5, 72]] by decide +kernel]
  exact head2221_2
theorem block2221_3_0_11 : part kit data 2 2 1 [5, 80] (win p22_3 0 11) 27819944312034586070800674655556324622958692125919 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3_11_22 : part kit data 2 2 1 [5, 80] (win p22_3 11 11) 346324497145423089073757676750372692991496421916528 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_3Join_0_22 : part kit data 2 2 1 [5, 80] (win p22_3 0 22) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=11) (m:=11) block2221_3_0_11 block2221_3_11_22 (by decide +kernel)
theorem head2221_3 : [[5, 80]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_3) (n:=22) (by decide +kernel) block2221_3Join_0_22) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_3Unit : (win reps2 3 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 3 1 = [[5, 80]] by decide +kernel]
  exact head2221_3
theorem block2221_4_0_11 : part kit data 2 2 1 [5, 258] (win p22_4 0 11) 332447544516626378607954495389130659874135935270527 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4_11_22 : part kit data 2 2 1 [5, 258] (win p22_4 11 11) 225817201456947141386251125717535472226003647258622 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4_22_25 : part kit data 2 2 1 [5, 258] (win p22_4 22 3) 146181920026963971186134230295149049363413967310378 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_4Join_11_25 : part kit data 2 2 1 [5, 258] (win p22_4 11 14) 371996266988524371424627454524863495420047713951742 = true :=
  splitPart (i:=11) (n:=11) (m:=3) block2221_4_11_22 block2221_4_22_25 (by decide +kernel)
theorem block2221_4Join_0_25 : part kit data 2 2 1 [5, 258] (win p22_4 0 25) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=11) (m:=14) block2221_4_0_11 block2221_4Join_11_25 (by decide +kernel)
theorem head2221_4 : [[5, 258]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_4) (n:=25) (by decide +kernel) block2221_4Join_0_25) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_4Unit : (win reps2 4 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 4 1 = [[5, 258]] by decide +kernel]
  exact head2221_4

end EFL13M33Three.QuadNine.OddFour.Tables.Y2

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y2
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block2221_5_0_12 : part kit data 2 2 1 [68, 129] (win p22_5 0 12) 219770798753556948827783157347534816524540636018054 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5_12_25 : part kit data 2 2 1 [68, 129] (win p22_5 12 13) 54833095696550960584330459061014362985018392332921 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5_25_27 : part kit data 2 2 1 [68, 129] (win p22_5 25 2) 298356892814469815468977310447971450605710033813504 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_5Join_12_27 : part kit data 2 2 1 [68, 129] (win p22_5 12 15) 347317554870764511804788071732282566093784287300217 = true :=
  splitPart (i:=12) (n:=13) (m:=2) block2221_5_12_25 block2221_5_25_27 (by decide +kernel)
theorem block2221_5Join_0_27 : part kit data 2 2 1 [68, 129] (win p22_5 0 27) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=15) block2221_5_0_12 block2221_5Join_12_27 (by decide +kernel)
theorem head2221_5 : [[68, 129]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_5) (n:=27) (by decide +kernel) block2221_5Join_0_27) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_5Unit : (win reps2 5 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 5 1 = [[68, 129]] by decide +kernel]
  exact head2221_5
theorem block2221_6_0_10 : part kit data 2 2 1 [68, 144] (win p22_6 0 10) 63576498071931496536425602644898079411240467446848 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6_10_22 : part kit data 2 2 1 [68, 144] (win p22_6 10 12) 228621066857186396056259700820788908318098263335701 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6_22_26 : part kit data 2 2 1 [68, 144] (win p22_6 22 4) 111176887240572985493452447573963359327552777781930 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_6Join_10_26 : part kit data 2 2 1 [68, 144] (win p22_6 10 16) 322259934275138621709096264020024440715242194592703 = true :=
  splitPart (i:=10) (n:=12) (m:=4) block2221_6_10_22 block2221_6_22_26 (by decide +kernel)
theorem block2221_6Join_0_26 : part kit data 2 2 1 [68, 144] (win p22_6 0 26) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=10) (m:=16) block2221_6_0_10 block2221_6Join_10_26 (by decide +kernel)
theorem head2221_6 : [[68, 144]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_6) (n:=26) (by decide +kernel) block2221_6Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_6Unit : (win reps2 6 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 6 1 = [[68, 144]] by decide +kernel]
  exact head2221_6
theorem block2221_7_0_12 : part kit data 2 2 1 [68, 264] (win p22_7 0 12) 214572645710299862147466440370507652935258263101305 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7_12_24 : part kit data 2 2 1 [68, 264] (win p22_7 12 12) 247261870810549079368135752413989582180509403508870 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7_24_26 : part kit data 2 2 1 [68, 264] (win p22_7 24 2) 298169182016501615813239811380885544055443950665728 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen1 qtab2 qtab2 qtab1 (by decide +kernel)
theorem block2221_7Join_12_26 : part kit data 2 2 1 [68, 264] (win p22_7 12 14) 346643983031062414565692963443598212883875375018118 = true :=
  splitPart (i:=12) (n:=12) (m:=2) block2221_7_12_24 block2221_7_24_26 (by decide +kernel)
theorem block2221_7Join_0_26 : part kit data 2 2 1 [68, 264] (win p22_7 0 26) 374144419156711147060143317175368453031918731001855 = true :=
  splitPart (i:=0) (n:=12) (m:=14) block2221_7_0_12 block2221_7Join_12_26 (by decide +kernel)
theorem head2221_7 : [[68, 264]].all (rowCheck kit data bundle 2 2 2 1) = true :=
  finishPart (a:=2) (pack:=bundle) (endPart (gs:=p22_7) (n:=26) (by decide +kernel) block2221_7Join_0_26) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head2221_7Unit : (win reps2 7 1).all (rowCheck kit data bundle 2 2 2 1) = true := by
  rw [show win reps2 7 1 = [[68, 264]] by decide +kernel]
  exact head2221_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y2

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y2
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book2221Join_0_2 : (win reps2 0 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=1) (m:=1) head2221_0Unit head2221_1Unit
theorem book2221Join_2_4 : (win reps2 2 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=2) (n:=1) (m:=1) head2221_2Unit head2221_3Unit
theorem book2221Join_0_4 : (win reps2 0 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=2) (m:=2) book2221Join_0_2 book2221Join_2_4
theorem book2221Join_4_6 : (win reps2 4 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=4) (n:=1) (m:=1) head2221_4Unit head2221_5Unit
theorem book2221Join_6_8 : (win reps2 6 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=6) (n:=1) (m:=1) head2221_6Unit head2221_7Unit
theorem book2221Join_4_8 : (win reps2 4 4).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=4) (n:=2) (m:=2) book2221Join_4_6 book2221Join_6_8
theorem book2221Join_0_8 : (win reps2 0 8).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=4) (m:=4) book2221Join_0_4 book2221Join_4_8
theorem book2221 : (kit.heads 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  endAll (xs:=reps2) (n:=8) (by decide +kernel) book2221Join_0_8

end EFL13M33Three.QuadNine.OddFour.Tables.Y2

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y2
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allBook : Book kit data bundle :=
  dispatch kit data bundle book4300 book4210 book4111 book3310 book3220 book3211 book2221
theorem allPending : kit.Pending bundle := pending kit data bundle allFacts allBook

end EFL13M33Three.QuadNine.OddFour.Tables.Y2
namespace EFL13M33Three.QuadNine.OddFour.Tables.Y2
open OddThree.OrbitRows
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem cellInput : OddFour.CellsOK kit := OddFour.Cells.Y2.asCells (K:=kit) (by decide +kernel)
theorem assembled : ∃ K : Slim.Kit roots, OddFour.CellsOK K ∧ K.Checked := by
  refine ⟨kit,cellInput,?_⟩
  intro a b c d hs q hq
  exact ⟨kit.lookup bundle a b q, allPending a b c d hs q hq⟩
end EFL13M33Three.QuadNine.OddFour.Tables.Y2

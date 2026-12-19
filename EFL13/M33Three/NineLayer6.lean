module
public import EFL13.M33Three.NineLayer5
@[expose] public section
namespace EFL13M33Three.NineSplit.Rise
open Seven
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def s6_0 : List Nat := [7, 25, 1034, 1044, 1057, 1216]
def s6_1 : List Nat := [7, 25, 1034, 1044, 1120, 1408]
def s6_2 : List Nat := [7, 25, 1034, 1057, 1092, 1168]
def s6_3 : List Nat := [7, 25, 1034, 1057, 1092, 1408]
def s6_4 : List Nat := [7, 25, 1034, 1057, 1216, 1792]
def s6_5 : List Nat := [7, 25, 1034, 1060, 1104, 1408]
def s6_6 : List Nat := [7, 25, 1034, 1060, 1216, 1792]
def s6_7 : List Nat := [7, 25, 1057, 1090, 1156, 1288]
def s6_8 : List Nat := [7, 25, 1057, 1090, 1156, 1792]
def s6_9 : List Nat := [7, 25, 1057, 1090, 1160, 1792]
def s6_10 : List Nat := [7, 25, 1058, 1092, 1160, 1296]
def s6_11 : List Nat := [7, 25, 1058, 1092, 1160, 1792]
def s6_12 : List Nat := [7, 56, 1033, 1042, 1060, 1216]
def s6_13 : List Nat := [7, 56, 1033, 1042, 1092, 1184]
def s6_14 : List Nat := [7, 56, 1033, 1042, 1092, 1408]
def s6_15 : List Nat := [7, 56, 1033, 1042, 1216, 1792]
def s6_16 : List Nat := [7, 56, 1033, 1090, 1156, 1296]
def s6_17 : List Nat := [7, 56, 1033, 1090, 1156, 1792]
def s6_18 : List Nat := [7, 56, 1033, 1090, 1168, 1792]
def s6_19 : List Nat := [7, 56, 1089, 1154, 1284, 1544]
def s6_20 : List Nat := [7, 56, 1089, 1154, 1288, 1552]
def layer6 : Layer := [s6_0,s6_1,s6_2,s6_3,s6_4,s6_5,s6_6,s6_7,s6_8,s6_9,s6_10,s6_11,s6_12,s6_13,s6_14,s6_15,s6_16,s6_17,s6_18,s6_19,s6_20]
private def chunk6_0_0 : List Link := [⟨1216,0,3582863703552528,3582863703552528⟩,⟨1344,0,3582859677020688,3582859677020688⟩,⟨1600,0,3582730828001808,3582791225979408⟩,⟨1408,0,3582859173704208,3582855398830608⟩,⟨1664,0,3582730324685328,3582786947789328⟩,⟨1792,0,3582718245089808,3582718245089808⟩]
private theorem testchunk6_0_0 : chunk6_0_0.all (fits9 s5_0 layer6) = true := by decide +kernel
private def edges6_0 : List Link := chunk6_0_0
theorem step6_0 : Step9 true s5_0 layer6 := move9 edges6_0 (by decide +kernel) (testchunk6_0_0)
private def chunk6_1_0 : List Link := [⟨1168,2,3582863703552528,3582863703552528⟩,⟨1296,2,3582859677020688,3582859677020688⟩,⟨1552,2,3582730828001808,3582791225979408⟩,⟨1408,3,3582863703552528,3582863703552528⟩,⟨1664,3,3582799279043088,3582799279043088⟩,⟨1792,3,3582791225979408,3582730828001808⟩]
private theorem testchunk6_1_0 : chunk6_1_0.all (fits9 s5_1 layer6) = true := by decide +kernel
private def edges6_1 : List Link := chunk6_1_0
theorem step6_1 : Step9 true s5_1 layer6 := move9 edges6_1 (by decide +kernel) (testchunk6_1_0)
private def chunk6_2_0 : List Link := [⟨1044,0,3582863703552528,3582863703552528⟩,⟨1284,3,3582855398830608,3582859173704208⟩,⟨1540,3,3582662125302288,3582790471004688⟩,⟨1296,3,3582855398691888,3582859173565488⟩,⟨1552,3,3582662125163568,3582790470865968⟩,⟨1792,4,3582863703552528,3582863703552528⟩]
private theorem testchunk6_2_0 : chunk6_2_0.all (fits9 s5_2 layer6) = true := by decide +kernel
private def edges6_2 : List Link := chunk6_2_0
theorem step6_2 : Step9 true s5_2 layer6 := move9 edges6_2 (by decide +kernel) (testchunk6_2_0)
private def chunk6_3_0 : List Link := [⟨1288,7,3582863703552528,3582863703552528⟩,⟨1544,7,3582799279043088,3582799279043088⟩,⟨1296,7,3582863703491088,3582863703491088⟩,⟨1552,7,3582799278981648,3582799278981648⟩,⟨1792,8,3582863703552528,3582863703552528⟩]
private theorem testchunk6_3_0 : chunk6_3_0.all (fits9 s5_3 layer6) = true := by decide +kernel
private def edges6_3 : List Link := chunk6_3_0
theorem step6_3 : Step9 true s5_3 layer6 := move9 edges6_3 (by decide +kernel) (testchunk6_3_0)
private def chunk6_4_0 : List Link := [⟨1044,2,3582863703490848,3582863703490848⟩,⟨1284,7,3582859677020688,3582859677020688⟩,⟨1540,7,3582730828001808,3582791225979408⟩,⟨1296,7,3582859173565488,3582855398691888⟩,⟨1552,7,3582730324546608,3582786947650608⟩,⟨1792,9,3582863703552528,3582863703552528⟩]
private theorem testchunk6_4_0 : chunk6_4_0.all (fits9 s5_4 layer6) = true := by decide +kernel
private def edges6_4 : List Link := chunk6_4_0
theorem step6_4 : Step9 true s5_4 layer6 := move9 edges6_4 (by decide +kernel) (testchunk6_4_0)
private def chunk6_5_0 : List Link := [⟨1036,3,3582863703552288,3582863703552288⟩,⟨1044,3,3582863703490848,3582863703490848⟩,⟨1540,8,3582730828001808,3582791225979408⟩,⟨1544,9,3582730828001808,3582791225979408⟩,⟨1552,9,3582730827940368,3582791225917968⟩]
private theorem testchunk6_5_0 : chunk6_5_0.all (fits9 s5_5 layer6) = true := by decide +kernel
private def edges6_5 : List Link := chunk6_5_0
theorem step6_5 : Step9 true s5_5 layer6 := move9 edges6_5 (by decide +kernel) (testchunk6_5_0)
private def chunk6_6_0 : List Link := [⟨1034,4,3582863703552528,3582863703552528⟩,⟨1042,4,3582863703491088,3582863703491088⟩,⟨1036,4,3582863703552288,3582863703552288⟩,⟨1044,4,3582863703490848,3582863703490848⟩]
private theorem testchunk6_6_0 : chunk6_6_0.all (fits9 s5_6 layer6) = true := by decide +kernel
private def edges6_6 : List Link := chunk6_6_0
theorem step6_6 : Step9 true s5_6 layer6 := move9 edges6_6 (by decide +kernel) (testchunk6_6_0)
private def chunk6_7_0 : List Link := [⟨1153,0,3582863184507408,3582863420437008⟩,⟨1281,0,3582851104911888,3582859126518288⟩,⟨1537,0,3582593406874128,3582790408090128⟩,⟨1408,1,3582863703552528,3582863703552528⟩,⟨1664,1,3582799279043088,3582799279043088⟩,⟨1792,1,3582791225979408,3582730828001808⟩]
private theorem testchunk6_7_0 : chunk6_7_0.all (fits9 s5_7 layer6) = true := by decide +kernel
private def edges6_7 : List Link := chunk6_7_0
theorem step6_7 : Step9 true s5_7 layer6 := move9 edges6_7 (by decide +kernel) (testchunk6_7_0)
private def chunk6_8_0 : List Link := [⟨1153,2,3582863184507408,3582863420437008⟩,⟨1281,2,3582851104911888,3582859126518288⟩,⟨1537,2,3582593406874128,3582790408090128⟩,⟨1408,5,3582863703552528,3582863703552528⟩,⟨1664,5,3582799279043088,3582799279043088⟩,⟨1792,5,3582791225979408,3582730828001808⟩]
private theorem testchunk6_8_0 : chunk6_8_0.all (fits9 s5_8 layer6) = true := by decide +kernel
private def edges6_8 : List Link := chunk6_8_0
theorem step6_8 : Step9 true s5_8 layer6 := move9 edges6_8 (by decide +kernel) (testchunk6_8_0)
private def chunk6_9_0 : List Link := [⟨1281,3,3582851104911888,3582859126518288⟩,⟨1537,3,3582593406874128,3582790408090128⟩,⟨1296,5,3582855398830608,3582859173704208⟩,⟨1552,5,3582662125302288,3582790471004688⟩,⟨1792,6,3582863703552528,3582863703552528⟩]
private theorem testchunk6_9_0 : chunk6_9_0.all (fits9 s5_9 layer6) = true := by decide +kernel
private def edges6_9 : List Link := chunk6_9_0
theorem step6_9 : Step9 true s5_9 layer6 := move9 edges6_9 (by decide +kernel) (testchunk6_9_0)
private def chunk6_10_0 : List Link := [⟨1537,4,3582593406874128,3582790408090128⟩,⟨1044,1,3582863703552528,3582863703552528⟩,⟨1540,6,3582593406874128,3582790408090128⟩,⟨1552,6,3582593406735408,3582790407951408⟩]
private theorem testchunk6_10_0 : chunk6_10_0.all (fits9 s5_10 layer6) = true := by decide +kernel
private def edges6_10 : List Link := chunk6_10_0
theorem step6_10 : Step9 true s5_10 layer6 := move9 edges6_10 (by decide +kernel) (testchunk6_10_0)
private def chunk6_11_0 : List Link := [⟨1281,7,3582851104911888,3582859126518288⟩,⟨1537,7,3582593406874128,3582790408090128⟩,⟨1296,10,3582863703552528,3582863703552528⟩,⟨1552,10,3582799279043088,3582799279043088⟩,⟨1792,11,3582863703552528,3582863703552528⟩]
private theorem testchunk6_11_0 : chunk6_11_0.all (fits9 s5_11 layer6) = true := by decide +kernel
private def edges6_11 : List Link := chunk6_11_0
theorem step6_11 : Step9 true s5_11 layer6 := move9 edges6_11 (by decide +kernel) (testchunk6_11_0)
private def chunk6_12_0 : List Link := [⟨1537,8,3582593406874128,3582790408090128⟩,⟨1544,11,3582730828001808,3582791225979408⟩,⟨1552,11,3582730827940368,3582791225917968⟩]
private theorem testchunk6_12_0 : chunk6_12_0.all (fits9 s5_12 layer6) = true := by decide +kernel
private def edges6_12 : List Link := chunk6_12_0
theorem step6_12 : Step9 true s5_12 layer6 := move9 edges6_12 (by decide +kernel) (testchunk6_12_0)
private def chunk6_13_0 : List Link := [⟨1537,9,3582593406874128,3582790408090128⟩,⟨1044,5,3582863703490848,3582863703490848⟩,⟨1540,11,3582662125302288,3582790471004688⟩,⟨1552,11,3582662093706288,3582790203479088⟩]
private theorem testchunk6_13_0 : chunk6_13_0.all (fits9 s5_13 layer6) = true := by decide +kernel
private def edges6_13 : List Link := chunk6_13_0
theorem step6_13 : Step9 true s5_13 layer6 := move9 edges6_13 (by decide +kernel) (testchunk6_13_0)
private def chunk6_14_0 : List Link := [⟨1036,6,3582863703552288,3582863703552288⟩,⟨1044,6,3582863703490848,3582863703490848⟩]
private theorem testchunk6_14_0 : chunk6_14_0.all (fits9 s5_14 layer6) = true := by decide +kernel
private def edges6_14 : List Link := chunk6_14_0
theorem step6_14 : Step9 true s5_14 layer6 := move9 edges6_14 (by decide +kernel) (testchunk6_14_0)
private def chunk6_15_0 : List Link := [⟨1216,12,3582863703552528,3582863703552528⟩,⟨1344,12,3582859677020688,3582859677020688⟩,⟨1600,12,3582730828001808,3582791225979408⟩,⟨1408,12,3582859173704208,3582855398830608⟩,⟨1664,12,3582730324685328,3582786947789328⟩,⟨1792,12,3582718245089808,3582718245089808⟩]
private theorem testchunk6_15_0 : chunk6_15_0.all (fits9 s5_15 layer6) = true := by decide +kernel
private def edges6_15 : List Link := chunk6_15_0
theorem step6_15 : Step9 true s5_15 layer6 := move9 edges6_15 (by decide +kernel) (testchunk6_15_0)
private def chunk6_16_0 : List Link := [⟨1184,13,3582863703552528,3582863703552528⟩,⟨1312,13,3582859677020688,3582859677020688⟩,⟨1568,13,3582730828001808,3582791225979408⟩,⟨1408,14,3582863703552528,3582863703552528⟩,⟨1664,14,3582799279043088,3582799279043088⟩,⟨1792,14,3582791225979408,3582730828001808⟩]
private theorem testchunk6_16_0 : chunk6_16_0.all (fits9 s5_16 layer6) = true := by decide +kernel
private def edges6_16 : List Link := chunk6_16_0
theorem step6_16 : Step9 true s5_16 layer6 := move9 edges6_16 (by decide +kernel) (testchunk6_16_0)
private def chunk6_17_0 : List Link := [⟨1060,12,3582863703552528,3582863703552528⟩,⟨1284,14,3582855398830608,3582859173704208⟩,⟨1540,14,3582662125302288,3582790471004688⟩,⟨1312,14,3582855395476803,3582859170350403⟩,⟨1568,14,3582662121948483,3582790467650883⟩,⟨1792,15,3582863703552528,3582863703552528⟩]
private theorem testchunk6_17_0 : chunk6_17_0.all (fits9 s5_17 layer6) = true := by decide +kernel
private def edges6_17 : List Link := chunk6_17_0
theorem step6_17 : Step9 true s5_17 layer6 := move9 edges6_17 (by decide +kernel) (testchunk6_17_0)
private def chunk6_18_0 : List Link := [⟨1296,16,3582863703552528,3582863703552528⟩,⟨1552,16,3582799279043088,3582799279043088⟩,⟨1312,16,3582863702569488,3582863702569488⟩,⟨1568,16,3582799278060048,3582799278060048⟩,⟨1792,17,3582863703552528,3582863703552528⟩]
private theorem testchunk6_18_0 : chunk6_18_0.all (fits9 s5_18 layer6) = true := by decide +kernel
private def edges6_18 : List Link := chunk6_18_0
theorem step6_18 : Step9 true s5_18 layer6 := move9 edges6_18 (by decide +kernel) (testchunk6_18_0)
private def chunk6_19_0 : List Link := [⟨1060,13,3582863702569248,3582863702569248⟩,⟨1284,16,3582859677020688,3582859677020688⟩,⟨1540,16,3582730828001808,3582791225979408⟩,⟨1312,16,3582859170350403,3582855395476803⟩,⟨1568,16,3582730321331523,3582786944435523⟩,⟨1792,18,3582863703552528,3582863703552528⟩]
private theorem testchunk6_19_0 : chunk6_19_0.all (fits9 s5_19 layer6) = true := by decide +kernel
private def edges6_19 : List Link := chunk6_19_0
theorem step6_19 : Step9 true s5_19 layer6 := move9 edges6_19 (by decide +kernel) (testchunk6_19_0)
private def chunk6_20_0 : List Link := [⟨1044,14,3582863703552288,3582863703552288⟩,⟨1060,14,3582863702569248,3582863702569248⟩,⟨1540,17,3582730828001808,3582791225979408⟩,⟨1552,18,3582730828001808,3582791225979408⟩,⟨1568,18,3582730827018768,3582791224996368⟩]
private theorem testchunk6_20_0 : chunk6_20_0.all (fits9 s5_20 layer6) = true := by decide +kernel
private def edges6_20 : List Link := chunk6_20_0
theorem step6_20 : Step9 true s5_20 layer6 := move9 edges6_20 (by decide +kernel) (testchunk6_20_0)
private def chunk6_21_0 : List Link := [⟨1042,15,3582863703552528,3582863703552528⟩,⟨1058,15,3582863702569488,3582863702569488⟩,⟨1044,15,3582863703552288,3582863703552288⟩,⟨1060,15,3582863702569248,3582863702569248⟩]
private theorem testchunk6_21_0 : chunk6_21_0.all (fits9 s5_21 layer6) = true := by decide +kernel
private def edges6_21 : List Link := chunk6_21_0
theorem step6_21 : Step9 true s5_21 layer6 := move9 edges6_21 (by decide +kernel) (testchunk6_21_0)
private def chunk6_22_0 : List Link := [⟨1544,19,3582863703552528,3582863703552528⟩,⟨1552,19,3582863703491088,3582863703491088⟩,⟨1568,19,3582863701525008,3582863702446608⟩]
private theorem testchunk6_22_0 : chunk6_22_0.all (fits9 s5_22 layer6) = true := by decide +kernel
private def edges6_22 : List Link := chunk6_22_0
theorem step6_22 : Step9 true s5_22 layer6 := move9 edges6_22 (by decide +kernel) (testchunk6_22_0)
private def chunk6_23_0 : List Link := [⟨1044,16,3582863703490593,3582863703490818⟩,⟨1060,16,3582863701524513,3582863702446338⟩,⟨1540,19,3582799279043088,3582799279043088⟩,⟨1552,20,3582863703552528,3582863703552528⟩,⟨1568,20,3582863702569488,3582863702569488⟩]
private theorem testchunk6_23_0 : chunk6_23_0.all (fits9 s5_23 layer6) = true := by decide +kernel
private def edges6_23 : List Link := chunk6_23_0
theorem step6_23 : Step9 true s5_23 layer6 := move9 edges6_23 (by decide +kernel) (testchunk6_23_0)
private def chunk6_24_0 : List Link := [⟨1036,17,3582863703552033,3582863703552258⟩,⟨1044,17,3582863703490593,3582863703490818⟩,⟨1060,17,3582863701524513,3582863702446338⟩]
private theorem testchunk6_24_0 : chunk6_24_0.all (fits9 s5_24 layer6) = true := by decide +kernel
private def edges6_24 : List Link := chunk6_24_0
theorem step6_24 : Step9 true s5_24 layer6 := move9 edges6_24 (by decide +kernel) (testchunk6_24_0)
private def chunk6_25_0 : List Link := [⟨1042,18,3582863703491073,3582863703491073⟩,⟨1058,18,3582863701524993,3582863702446593⟩,⟨1044,18,3582863703490593,3582863703490818⟩,⟨1060,18,3582863701524513,3582863702446338⟩]
private theorem testchunk6_25_0 : chunk6_25_0.all (fits9 s5_25 layer6) = true := by decide +kernel
private def edges6_25 : List Link := chunk6_25_0
theorem step6_25 : Step9 true s5_25 layer6 := move9 edges6_25 (by decide +kernel) (testchunk6_25_0)
theorem layerOK6 : NF 2 4 layer6 := by
  apply growFan layerOK5
  intro t h
  simp only [layer5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact step6_0
  · exact step6_1
  · exact step6_2
  · exact step6_3
  · exact step6_4
  · exact step6_5
  · exact step6_6
  · exact step6_7
  · exact step6_8
  · exact step6_9
  · exact step6_10
  · exact step6_11
  · exact step6_12
  · exact step6_13
  · exact step6_14
  · exact step6_15
  · exact step6_16
  · exact step6_17
  · exact step6_18
  · exact step6_19
  · exact step6_20
  · exact step6_21
  · exact step6_22
  · exact step6_23
  · exact step6_24
  · exact step6_25

end EFL13M33Three.NineSplit.Rise

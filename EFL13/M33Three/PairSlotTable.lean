module
public import EFL13.M33Three.PairSlot
public import EFL13.M33Three.PairSnel
@[expose] public section
namespace EFLPairSlotTable
open EFLPairDerivation
set_option maxHeartbeats 0
def s0_1 : List Nat := [3, 7, 11, 19, 35, 67, 131, 259, 515, 1027, 2051, 4099]
theorem c0_1 : (EFLTree.shortMasks 13).filter (through 0 1) = s0_1 := by decide +kernel
def s0_2 : List Nat := [7, 5, 13, 21, 37, 69, 133, 261, 517, 1029, 2053, 4101]
theorem c0_2 : (EFLTree.shortMasks 13).filter (through 0 2) = s0_2 := by decide +kernel
def s0_3 : List Nat := [11, 13, 9, 25, 41, 73, 137, 265, 521, 1033, 2057, 4105]
theorem c0_3 : (EFLTree.shortMasks 13).filter (through 0 3) = s0_3 := by decide +kernel
def s0_4 : List Nat := [19, 21, 25, 17, 49, 81, 145, 273, 529, 1041, 2065, 4113]
theorem c0_4 : (EFLTree.shortMasks 13).filter (through 0 4) = s0_4 := by decide +kernel
def s0_5 : List Nat := [35, 37, 41, 49, 33, 97, 161, 289, 545, 1057, 2081, 4129]
theorem c0_5 : (EFLTree.shortMasks 13).filter (through 0 5) = s0_5 := by decide +kernel
def s0_6 : List Nat := [67, 69, 73, 81, 97, 65, 193, 321, 577, 1089, 2113, 4161]
theorem c0_6 : (EFLTree.shortMasks 13).filter (through 0 6) = s0_6 := by decide +kernel
def s0_7 : List Nat := [131, 133, 137, 145, 161, 193, 129, 385, 641, 1153, 2177, 4225]
theorem c0_7 : (EFLTree.shortMasks 13).filter (through 0 7) = s0_7 := by decide +kernel
def s0_8 : List Nat := [259, 261, 265, 273, 289, 321, 385, 257, 769, 1281, 2305, 4353]
theorem c0_8 : (EFLTree.shortMasks 13).filter (through 0 8) = s0_8 := by decide +kernel
def s0_9 : List Nat := [515, 517, 521, 529, 545, 577, 641, 769, 513, 1537, 2561, 4609]
theorem c0_9 : (EFLTree.shortMasks 13).filter (through 0 9) = s0_9 := by decide +kernel
def s0_10 : List Nat := [1027, 1029, 1033, 1041, 1057, 1089, 1153, 1281, 1537, 1025, 3073, 5121]
theorem c0_10 : (EFLTree.shortMasks 13).filter (through 0 10) = s0_10 := by decide +kernel
def s0_11 : List Nat := [2051, 2053, 2057, 2065, 2081, 2113, 2177, 2305, 2561, 3073, 2049, 6145]
theorem c0_11 : (EFLTree.shortMasks 13).filter (through 0 11) = s0_11 := by decide +kernel
def s0_12 : List Nat := [4099, 4101, 4105, 4113, 4129, 4161, 4225, 4353, 4609, 5121, 6145, 4097]
theorem c0_12 : (EFLTree.shortMasks 13).filter (through 0 12) = s0_12 := by decide +kernel
def s1_2 : List Nat := [7, 6, 14, 22, 38, 70, 134, 262, 518, 1030, 2054, 4102]
theorem c1_2 : (EFLTree.shortMasks 13).filter (through 1 2) = s1_2 := by decide +kernel
def s1_3 : List Nat := [11, 14, 10, 26, 42, 74, 138, 266, 522, 1034, 2058, 4106]
theorem c1_3 : (EFLTree.shortMasks 13).filter (through 1 3) = s1_3 := by decide +kernel
def s1_4 : List Nat := [19, 22, 26, 18, 50, 82, 146, 274, 530, 1042, 2066, 4114]
theorem c1_4 : (EFLTree.shortMasks 13).filter (through 1 4) = s1_4 := by decide +kernel
def s1_5 : List Nat := [35, 38, 42, 50, 34, 98, 162, 290, 546, 1058, 2082, 4130]
theorem c1_5 : (EFLTree.shortMasks 13).filter (through 1 5) = s1_5 := by decide +kernel
def s1_6 : List Nat := [67, 70, 74, 82, 98, 66, 194, 322, 578, 1090, 2114, 4162]
theorem c1_6 : (EFLTree.shortMasks 13).filter (through 1 6) = s1_6 := by decide +kernel
def s1_7 : List Nat := [131, 134, 138, 146, 162, 194, 130, 386, 642, 1154, 2178, 4226]
theorem c1_7 : (EFLTree.shortMasks 13).filter (through 1 7) = s1_7 := by decide +kernel
def s1_8 : List Nat := [259, 262, 266, 274, 290, 322, 386, 258, 770, 1282, 2306, 4354]
theorem c1_8 : (EFLTree.shortMasks 13).filter (through 1 8) = s1_8 := by decide +kernel
def s1_9 : List Nat := [515, 518, 522, 530, 546, 578, 642, 770, 514, 1538, 2562, 4610]
theorem c1_9 : (EFLTree.shortMasks 13).filter (through 1 9) = s1_9 := by decide +kernel
def s1_10 : List Nat := [1027, 1030, 1034, 1042, 1058, 1090, 1154, 1282, 1538, 1026, 3074, 5122]
theorem c1_10 : (EFLTree.shortMasks 13).filter (through 1 10) = s1_10 := by decide +kernel
def s1_11 : List Nat := [2051, 2054, 2058, 2066, 2082, 2114, 2178, 2306, 2562, 3074, 2050, 6146]
theorem c1_11 : (EFLTree.shortMasks 13).filter (through 1 11) = s1_11 := by decide +kernel
def s1_12 : List Nat := [4099, 4102, 4106, 4114, 4130, 4162, 4226, 4354, 4610, 5122, 6146, 4098]
theorem c1_12 : (EFLTree.shortMasks 13).filter (through 1 12) = s1_12 := by decide +kernel
def s2_3 : List Nat := [13, 14, 12, 28, 44, 76, 140, 268, 524, 1036, 2060, 4108]
theorem c2_3 : (EFLTree.shortMasks 13).filter (through 2 3) = s2_3 := by decide +kernel
def s2_4 : List Nat := [21, 22, 28, 20, 52, 84, 148, 276, 532, 1044, 2068, 4116]
theorem c2_4 : (EFLTree.shortMasks 13).filter (through 2 4) = s2_4 := by decide +kernel
def s2_5 : List Nat := [37, 38, 44, 52, 36, 100, 164, 292, 548, 1060, 2084, 4132]
theorem c2_5 : (EFLTree.shortMasks 13).filter (through 2 5) = s2_5 := by decide +kernel
def s2_6 : List Nat := [69, 70, 76, 84, 100, 68, 196, 324, 580, 1092, 2116, 4164]
theorem c2_6 : (EFLTree.shortMasks 13).filter (through 2 6) = s2_6 := by decide +kernel
def s2_7 : List Nat := [133, 134, 140, 148, 164, 196, 132, 388, 644, 1156, 2180, 4228]
theorem c2_7 : (EFLTree.shortMasks 13).filter (through 2 7) = s2_7 := by decide +kernel
def s2_8 : List Nat := [261, 262, 268, 276, 292, 324, 388, 260, 772, 1284, 2308, 4356]
theorem c2_8 : (EFLTree.shortMasks 13).filter (through 2 8) = s2_8 := by decide +kernel
def s2_9 : List Nat := [517, 518, 524, 532, 548, 580, 644, 772, 516, 1540, 2564, 4612]
theorem c2_9 : (EFLTree.shortMasks 13).filter (through 2 9) = s2_9 := by decide +kernel
def s2_10 : List Nat := [1029, 1030, 1036, 1044, 1060, 1092, 1156, 1284, 1540, 1028, 3076, 5124]
theorem c2_10 : (EFLTree.shortMasks 13).filter (through 2 10) = s2_10 := by decide +kernel
def s2_11 : List Nat := [2053, 2054, 2060, 2068, 2084, 2116, 2180, 2308, 2564, 3076, 2052, 6148]
theorem c2_11 : (EFLTree.shortMasks 13).filter (through 2 11) = s2_11 := by decide +kernel
def s2_12 : List Nat := [4101, 4102, 4108, 4116, 4132, 4164, 4228, 4356, 4612, 5124, 6148, 4100]
theorem c2_12 : (EFLTree.shortMasks 13).filter (through 2 12) = s2_12 := by decide +kernel
def s3_4 : List Nat := [25, 26, 28, 24, 56, 88, 152, 280, 536, 1048, 2072, 4120]
theorem c3_4 : (EFLTree.shortMasks 13).filter (through 3 4) = s3_4 := by decide +kernel
def s3_5 : List Nat := [41, 42, 44, 56, 40, 104, 168, 296, 552, 1064, 2088, 4136]
theorem c3_5 : (EFLTree.shortMasks 13).filter (through 3 5) = s3_5 := by decide +kernel
def s3_6 : List Nat := [73, 74, 76, 88, 104, 72, 200, 328, 584, 1096, 2120, 4168]
theorem c3_6 : (EFLTree.shortMasks 13).filter (through 3 6) = s3_6 := by decide +kernel
def s3_7 : List Nat := [137, 138, 140, 152, 168, 200, 136, 392, 648, 1160, 2184, 4232]
theorem c3_7 : (EFLTree.shortMasks 13).filter (through 3 7) = s3_7 := by decide +kernel
def s3_8 : List Nat := [265, 266, 268, 280, 296, 328, 392, 264, 776, 1288, 2312, 4360]
theorem c3_8 : (EFLTree.shortMasks 13).filter (through 3 8) = s3_8 := by decide +kernel
def s3_9 : List Nat := [521, 522, 524, 536, 552, 584, 648, 776, 520, 1544, 2568, 4616]
theorem c3_9 : (EFLTree.shortMasks 13).filter (through 3 9) = s3_9 := by decide +kernel
def s3_10 : List Nat := [1033, 1034, 1036, 1048, 1064, 1096, 1160, 1288, 1544, 1032, 3080, 5128]
theorem c3_10 : (EFLTree.shortMasks 13).filter (through 3 10) = s3_10 := by decide +kernel
def s3_11 : List Nat := [2057, 2058, 2060, 2072, 2088, 2120, 2184, 2312, 2568, 3080, 2056, 6152]
theorem c3_11 : (EFLTree.shortMasks 13).filter (through 3 11) = s3_11 := by decide +kernel
def s3_12 : List Nat := [4105, 4106, 4108, 4120, 4136, 4168, 4232, 4360, 4616, 5128, 6152, 4104]
theorem c3_12 : (EFLTree.shortMasks 13).filter (through 3 12) = s3_12 := by decide +kernel
def s4_5 : List Nat := [49, 50, 52, 56, 48, 112, 176, 304, 560, 1072, 2096, 4144]
theorem c4_5 : (EFLTree.shortMasks 13).filter (through 4 5) = s4_5 := by decide +kernel
def s4_6 : List Nat := [81, 82, 84, 88, 112, 80, 208, 336, 592, 1104, 2128, 4176]
theorem c4_6 : (EFLTree.shortMasks 13).filter (through 4 6) = s4_6 := by decide +kernel
def s4_7 : List Nat := [145, 146, 148, 152, 176, 208, 144, 400, 656, 1168, 2192, 4240]
theorem c4_7 : (EFLTree.shortMasks 13).filter (through 4 7) = s4_7 := by decide +kernel
def s4_8 : List Nat := [273, 274, 276, 280, 304, 336, 400, 272, 784, 1296, 2320, 4368]
theorem c4_8 : (EFLTree.shortMasks 13).filter (through 4 8) = s4_8 := by decide +kernel
def s4_9 : List Nat := [529, 530, 532, 536, 560, 592, 656, 784, 528, 1552, 2576, 4624]
theorem c4_9 : (EFLTree.shortMasks 13).filter (through 4 9) = s4_9 := by decide +kernel
def s4_10 : List Nat := [1041, 1042, 1044, 1048, 1072, 1104, 1168, 1296, 1552, 1040, 3088, 5136]
theorem c4_10 : (EFLTree.shortMasks 13).filter (through 4 10) = s4_10 := by decide +kernel
def s4_11 : List Nat := [2065, 2066, 2068, 2072, 2096, 2128, 2192, 2320, 2576, 3088, 2064, 6160]
theorem c4_11 : (EFLTree.shortMasks 13).filter (through 4 11) = s4_11 := by decide +kernel
def s4_12 : List Nat := [4113, 4114, 4116, 4120, 4144, 4176, 4240, 4368, 4624, 5136, 6160, 4112]
theorem c4_12 : (EFLTree.shortMasks 13).filter (through 4 12) = s4_12 := by decide +kernel
def s5_6 : List Nat := [97, 98, 100, 104, 112, 96, 224, 352, 608, 1120, 2144, 4192]
theorem c5_6 : (EFLTree.shortMasks 13).filter (through 5 6) = s5_6 := by decide +kernel
def s5_7 : List Nat := [161, 162, 164, 168, 176, 224, 160, 416, 672, 1184, 2208, 4256]
theorem c5_7 : (EFLTree.shortMasks 13).filter (through 5 7) = s5_7 := by decide +kernel
def s5_8 : List Nat := [289, 290, 292, 296, 304, 352, 416, 288, 800, 1312, 2336, 4384]
theorem c5_8 : (EFLTree.shortMasks 13).filter (through 5 8) = s5_8 := by decide +kernel
def s5_9 : List Nat := [545, 546, 548, 552, 560, 608, 672, 800, 544, 1568, 2592, 4640]
theorem c5_9 : (EFLTree.shortMasks 13).filter (through 5 9) = s5_9 := by decide +kernel
def s5_10 : List Nat := [1057, 1058, 1060, 1064, 1072, 1120, 1184, 1312, 1568, 1056, 3104, 5152]
theorem c5_10 : (EFLTree.shortMasks 13).filter (through 5 10) = s5_10 := by decide +kernel
def s5_11 : List Nat := [2081, 2082, 2084, 2088, 2096, 2144, 2208, 2336, 2592, 3104, 2080, 6176]
theorem c5_11 : (EFLTree.shortMasks 13).filter (through 5 11) = s5_11 := by decide +kernel
def s5_12 : List Nat := [4129, 4130, 4132, 4136, 4144, 4192, 4256, 4384, 4640, 5152, 6176, 4128]
theorem c5_12 : (EFLTree.shortMasks 13).filter (through 5 12) = s5_12 := by decide +kernel
def s6_7 : List Nat := [193, 194, 196, 200, 208, 224, 192, 448, 704, 1216, 2240, 4288]
theorem c6_7 : (EFLTree.shortMasks 13).filter (through 6 7) = s6_7 := by decide +kernel
def s6_8 : List Nat := [321, 322, 324, 328, 336, 352, 448, 320, 832, 1344, 2368, 4416]
theorem c6_8 : (EFLTree.shortMasks 13).filter (through 6 8) = s6_8 := by decide +kernel
def s6_9 : List Nat := [577, 578, 580, 584, 592, 608, 704, 832, 576, 1600, 2624, 4672]
theorem c6_9 : (EFLTree.shortMasks 13).filter (through 6 9) = s6_9 := by decide +kernel
def s6_10 : List Nat := [1089, 1090, 1092, 1096, 1104, 1120, 1216, 1344, 1600, 1088, 3136, 5184]
theorem c6_10 : (EFLTree.shortMasks 13).filter (through 6 10) = s6_10 := by decide +kernel
def s6_11 : List Nat := [2113, 2114, 2116, 2120, 2128, 2144, 2240, 2368, 2624, 3136, 2112, 6208]
theorem c6_11 : (EFLTree.shortMasks 13).filter (through 6 11) = s6_11 := by decide +kernel
def s6_12 : List Nat := [4161, 4162, 4164, 4168, 4176, 4192, 4288, 4416, 4672, 5184, 6208, 4160]
theorem c6_12 : (EFLTree.shortMasks 13).filter (through 6 12) = s6_12 := by decide +kernel
def s7_8 : List Nat := [385, 386, 388, 392, 400, 416, 448, 384, 896, 1408, 2432, 4480]
theorem c7_8 : (EFLTree.shortMasks 13).filter (through 7 8) = s7_8 := by decide +kernel
def s7_9 : List Nat := [641, 642, 644, 648, 656, 672, 704, 896, 640, 1664, 2688, 4736]
theorem c7_9 : (EFLTree.shortMasks 13).filter (through 7 9) = s7_9 := by decide +kernel
def s7_10 : List Nat := [1153, 1154, 1156, 1160, 1168, 1184, 1216, 1408, 1664, 1152, 3200, 5248]
theorem c7_10 : (EFLTree.shortMasks 13).filter (through 7 10) = s7_10 := by decide +kernel
def s7_11 : List Nat := [2177, 2178, 2180, 2184, 2192, 2208, 2240, 2432, 2688, 3200, 2176, 6272]
theorem c7_11 : (EFLTree.shortMasks 13).filter (through 7 11) = s7_11 := by decide +kernel
def s7_12 : List Nat := [4225, 4226, 4228, 4232, 4240, 4256, 4288, 4480, 4736, 5248, 6272, 4224]
theorem c7_12 : (EFLTree.shortMasks 13).filter (through 7 12) = s7_12 := by decide +kernel
def s8_9 : List Nat := [769, 770, 772, 776, 784, 800, 832, 896, 768, 1792, 2816, 4864]
theorem c8_9 : (EFLTree.shortMasks 13).filter (through 8 9) = s8_9 := by decide +kernel
def s8_10 : List Nat := [1281, 1282, 1284, 1288, 1296, 1312, 1344, 1408, 1792, 1280, 3328, 5376]
theorem c8_10 : (EFLTree.shortMasks 13).filter (through 8 10) = s8_10 := by decide +kernel
def s8_11 : List Nat := [2305, 2306, 2308, 2312, 2320, 2336, 2368, 2432, 2816, 3328, 2304, 6400]
theorem c8_11 : (EFLTree.shortMasks 13).filter (through 8 11) = s8_11 := by decide +kernel
def s8_12 : List Nat := [4353, 4354, 4356, 4360, 4368, 4384, 4416, 4480, 4864, 5376, 6400, 4352]
theorem c8_12 : (EFLTree.shortMasks 13).filter (through 8 12) = s8_12 := by decide +kernel
def s9_10 : List Nat := [1537, 1538, 1540, 1544, 1552, 1568, 1600, 1664, 1792, 1536, 3584, 5632]
theorem c9_10 : (EFLTree.shortMasks 13).filter (through 9 10) = s9_10 := by decide +kernel
def s9_11 : List Nat := [2561, 2562, 2564, 2568, 2576, 2592, 2624, 2688, 2816, 3584, 2560, 6656]
theorem c9_11 : (EFLTree.shortMasks 13).filter (through 9 11) = s9_11 := by decide +kernel
def s9_12 : List Nat := [4609, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5632, 6656, 4608]
theorem c9_12 : (EFLTree.shortMasks 13).filter (through 9 12) = s9_12 := by decide +kernel
def s10_11 : List Nat := [3073, 3074, 3076, 3080, 3088, 3104, 3136, 3200, 3328, 3584, 3072, 7168]
theorem c10_11 : (EFLTree.shortMasks 13).filter (through 10 11) = s10_11 := by decide +kernel
def s10_12 : List Nat := [5121, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632, 7168, 5120]
theorem c10_12 : (EFLTree.shortMasks 13).filter (through 10 12) = s10_12 := by decide +kernel
def s11_12 : List Nat := [6145, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168, 6144]
theorem c11_12 : (EFLTree.shortMasks 13).filter (through 11 12) = s11_12 := by decide +kernel
end EFLPairSlotTable

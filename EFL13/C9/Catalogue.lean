module
public import EFL13.M22.Kernel
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL13RankSixCatalogue
open EFL13Geometry EFL13Completion

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def rows0 : List Row :=
  [(56, 0), (65, 0), (66, 1), (68, 2), (72, 3), (80, 4), (96, 5), (131, 2), (140, 1), (144, 3), (160, 4), (192, 6), (261, 3), (266, 4), (272, 1), (288, 2), (320, 7), (518, 5), (521, 6), (528, 2), (544, 1), (576, 8), (1028, 4), (1032, 2), (1041, 5), (1058, 3), (1088, 9), (2049, 1), (2056, 5), (2066, 6), (2084, 7), (2112, 10), (4098, 7), (4104, 8), (4116, 9), (4129, 10), (4160, 11), (8064, 0)]

theorem colors0 : checksColors rows0 = true := by decide +kernel
theorem pairs0 : checksPairs rows0 = true := by decide +kernel

def rows1 : List Row :=
  [(41, 0), (65, 1), (66, 0), (68, 2), (72, 3), (80, 4), (96, 5), (131, 2), (132, 1), (136, 4), (144, 3), (160, 6), (192, 7), (261, 3), (266, 1), (304, 2), (320, 6), (513, 4), (518, 5), (536, 6), (544, 1), (576, 8), (1025, 5), (1036, 7), (1042, 8), (1056, 3), (1088, 9), (2050, 3), (2056, 2), (2065, 7), (2084, 4), (2112, 10), (4097, 6), (4104, 5), (4116, 9), (4130, 7), (4160, 11), (8064, 0)]

theorem colors1 : checksColors rows1 = true := by decide +kernel
theorem pairs1 : checksPairs rows1 = true := by decide +kernel

def rows2 : List Row :=
  [(41, 0), (65, 1), (66, 0), (68, 2), (72, 3), (80, 4), (96, 5), (131, 2), (132, 1), (136, 4), (144, 3), (160, 6), (192, 7), (261, 3), (266, 1), (304, 2), (320, 6), (513, 4), (518, 5), (536, 6), (544, 1), (576, 8), (1026, 3), (1036, 7), (1041, 5), (1056, 4), (1088, 9), (2049, 6), (2056, 2), (2066, 7), (2084, 8), (2112, 10), (4097, 7), (4104, 5), (4116, 9), (4130, 10), (4160, 11), (8064, 0)]

theorem colors2 : checksColors rows2 = true := by decide +kernel
theorem pairs2 : checksPairs rows2 = true := by decide +kernel

def rows3 : List Row :=
  [(56, 0), (65, 0), (66, 1), (68, 2), (72, 3), (80, 4), (96, 5), (131, 2), (140, 1), (144, 3), (160, 4), (192, 6), (261, 3), (266, 4), (272, 1), (288, 2), (320, 7), (518, 5), (520, 2), (529, 6), (544, 1), (576, 8), (1028, 4), (1033, 5), (1040, 2), (1058, 3), (1088, 9), (2049, 1), (2056, 6), (2066, 7), (2084, 8), (2112, 10), (4098, 6), (4104, 7), (4116, 9), (4129, 10), (4160, 11), (8064, 0)]

theorem colors3 : checksColors rows3 = true := by decide +kernel
theorem pairs3 : checksPairs rows3 = true := by decide +kernel

def rows4 : List Row :=
  [(56, 0), (65, 0), (66, 1), (68, 2), (72, 3), (80, 4), (96, 5), (131, 2), (132, 1), (136, 4), (144, 3), (160, 6), (192, 7), (261, 3), (266, 5), (272, 1), (288, 2), (320, 6), (518, 4), (521, 1), (528, 2), (544, 3), (576, 8), (1036, 6), (1041, 5), (1058, 7), (1088, 9), (2049, 4), (2056, 2), (2066, 6), (2084, 8), (2112, 10), (4098, 3), (4104, 7), (4116, 9), (4129, 10), (4160, 11), (8064, 0)]

theorem colors4 : checksColors rows4 = true := by decide +kernel
theorem pairs4 : checksPairs rows4 = true := by decide +kernel

def rows5 : List Row :=
  [(56, 0), (65, 0), (66, 1), (68, 2), (72, 3), (80, 4), (96, 5), (131, 2), (140, 1), (144, 3), (160, 4), (192, 6), (261, 3), (264, 2), (274, 5), (288, 1), (320, 7), (518, 4), (520, 5), (528, 1), (545, 6), (576, 8), (1026, 3), (1033, 4), (1040, 2), (1060, 7), (1088, 9), (2049, 1), (2058, 6), (2068, 8), (2080, 2), (2112, 10), (4100, 5), (4104, 7), (4113, 9), (4130, 8), (4160, 11), (8064, 0)]

theorem colors5 : checksColors rows5 = true := by decide +kernel
theorem pairs5 : checksPairs rows5 = true := by decide +kernel

def rows6 : List Row :=
  [(56, 0), (65, 0), (66, 1), (68, 2), (72, 3), (80, 4), (96, 5), (131, 2), (132, 1), (136, 4), (144, 3), (160, 6), (192, 7), (261, 3), (266, 5), (272, 1), (288, 2), (320, 6), (518, 4), (520, 1), (529, 5), (544, 3), (576, 8), (1033, 6), (1042, 7), (1060, 8), (1088, 9), (2049, 1), (2060, 7), (2064, 2), (2082, 9), (2112, 10), (4098, 3), (4104, 2), (4116, 6), (4129, 4), (4160, 11), (8064, 0)]

theorem colors6 : checksColors rows6 = true := by decide +kernel
theorem pairs6 : checksPairs rows6 = true := by decide +kernel

def rows7 : List Row :=
  [(49, 0), (65, 1), (66, 0), (68, 2), (72, 3), (80, 4), (96, 5), (131, 2), (140, 1), (144, 3), (160, 4), (192, 6), (261, 3), (264, 2), (274, 1), (288, 6), (320, 7), (513, 4), (518, 5), (536, 6), (544, 1), (576, 8), (1028, 4), (1033, 5), (1040, 2), (1058, 3), (1088, 9), (2049, 6), (2058, 4), (2064, 5), (2084, 7), (2112, 10), (4097, 7), (4098, 6), (4116, 8), (4136, 9), (4160, 11), (8064, 0)]

theorem colors7 : checksColors rows7 = true := by decide +kernel
theorem pairs7 : checksPairs rows7 = true := by decide +kernel

def rows8 : List Row :=
  [(56, 0), (65, 0), (66, 1), (68, 2), (72, 3), (80, 4), (96, 5), (131, 2), (132, 1), (136, 4), (144, 3), (160, 6), (192, 7), (261, 3), (266, 5), (272, 1), (288, 2), (320, 6), (518, 4), (520, 1), (529, 5), (544, 3), (576, 8), (1033, 6), (1042, 7), (1060, 8), (1088, 9), (2050, 3), (2060, 7), (2064, 2), (2081, 1), (2112, 10), (4097, 4), (4104, 2), (4116, 6), (4130, 9), (4160, 11), (8064, 0)]

theorem colors8 : checksColors rows8 = true := by decide +kernel
theorem pairs8 : checksPairs rows8 = true := by decide +kernel

def rows9 : List Row :=
  [(50, 0), (65, 0), (66, 1), (68, 2), (72, 3), (80, 4), (96, 5), (131, 2), (132, 1), (136, 4), (144, 3), (160, 6), (192, 7), (261, 3), (266, 5), (272, 1), (288, 2), (320, 6), (518, 4), (529, 5), (552, 1), (576, 8), (1026, 3), (1033, 6), (1044, 7), (1056, 4), (1088, 9), (2050, 6), (2060, 8), (2064, 2), (2081, 7), (2112, 10), (4097, 1), (4098, 7), (4120, 9), (4132, 10), (4160, 11), (8064, 0)]

theorem colors9 : checksColors rows9 = true := by decide +kernel
theorem pairs9 : checksPairs rows9 = true := by decide +kernel

def rows10 : List Row :=
  [(56, 0), (65, 0), (66, 1), (68, 2), (72, 3), (80, 4), (96, 5), (131, 2), (132, 1), (136, 4), (144, 3), (160, 6), (192, 7), (261, 3), (266, 5), (272, 1), (288, 2), (320, 6), (518, 4), (520, 1), (529, 5), (544, 3), (576, 8), (1033, 6), (1044, 7), (1058, 8), (1088, 9), (2060, 8), (2066, 6), (2081, 1), (2112, 10), (4097, 4), (4098, 3), (4104, 2), (4112, 8), (4132, 9), (4160, 11), (8064, 0)]

theorem colors10 : checksColors rows10 = true := by decide +kernel
theorem pairs10 : checksPairs rows10 = true := by decide +kernel

def rows11 : List Row :=
  [(56, 0), (65, 0), (66, 1), (68, 2), (72, 3), (80, 4), (96, 5), (131, 2), (132, 1), (136, 4), (144, 3), (160, 6), (192, 7), (258, 3), (261, 4), (264, 1), (272, 2), (288, 7), (320, 6), (518, 5), (521, 6), (528, 1), (544, 2), (576, 8), (1034, 7), (1041, 5), (1060, 3), (1088, 9), (2060, 8), (2066, 6), (2081, 1), (2112, 10), (4097, 3), (4104, 2), (4116, 7), (4130, 4), (4160, 11), (8064, 0)]

theorem colors11 : checksColors rows11 = true := by decide +kernel
theorem pairs11 : checksPairs rows11 = true := by decide +kernel

def rows12 : List Row :=
  [(56, 0), (65, 0), (66, 1), (68, 2), (72, 3), (80, 4), (96, 5), (131, 2), (132, 1), (136, 4), (144, 3), (160, 6), (192, 7), (261, 3), (266, 5), (272, 1), (288, 2), (320, 6), (518, 4), (520, 1), (529, 5), (544, 3), (576, 8), (1033, 6), (1044, 7), (1058, 8), (1088, 9), (2050, 3), (2060, 8), (2064, 2), (2081, 1), (2112, 10), (4097, 4), (4104, 2), (4114, 6), (4132, 9), (4160, 11), (8064, 0)]

theorem colors12 : checksColors rows12 = true := by decide +kernel
theorem pairs12 : checksPairs rows12 = true := by decide +kernel

def rows13 : List Row :=
  [(56, 0), (65, 0), (66, 1), (68, 2), (72, 3), (80, 4), (96, 5), (131, 2), (132, 1), (136, 4), (144, 3), (160, 6), (192, 7), (258, 3), (261, 4), (264, 1), (272, 2), (288, 7), (320, 6), (513, 1), (518, 5), (520, 2), (528, 6), (544, 3), (576, 8), (1033, 5), (1042, 7), (1060, 8), (1088, 9), (2058, 6), (2068, 9), (2081, 10), (2112, 11), (4108, 7), (4113, 8), (4130, 4), (4160, 10), (8064, 0)]

theorem colors13 : checksColors rows13 = true := by decide +kernel
theorem pairs13 : checksPairs rows13 = true := by decide +kernel

def representatives (i : Fin 14) : List Row := [rows0, rows1, rows2, rows3, rows4, rows5, rows6, rows7, rows8, rows9, rows10, rows11, rows12, rows13].get i

theorem representatives_colorable (i : Fin 14) : Colorable (family (representatives i)) := by
  apply colors_sound
  fin_cases i
  · exact colors0
  · exact colors1
  · exact colors2
  · exact colors3
  · exact colors4
  · exact colors5
  · exact colors6
  · exact colors7
  · exact colors8
  · exact colors9
  · exact colors10
  · exact colors11
  · exact colors12
  · exact colors13

theorem representatives_exact (i : Fin 14) :
    Linear (family (representatives i)) ∧ Covers (family (representatives i)) := by
  apply pairs_sound
  fin_cases i
  · exact pairs0
  · exact pairs1
  · exact pairs2
  · exact pairs3
  · exact pairs4
  · exact pairs5
  · exact pairs6
  · exact pairs7
  · exact pairs8
  · exact pairs9
  · exact pairs10
  · exact pairs11
  · exact pairs12
  · exact pairs13

/-- Every family with the listed representative as its relabelled image is colourable. -/
theorem transported_colorable {F : Family} (i : Fin 14) (p : Equiv.Perm (Fin 13))
    (h : permFamily p F = family (representatives i)) : Colorable F := by
  apply colorable_of_permFamily p
  rw [h]
  exact representatives_colorable i


end EFL13RankSixCatalogue

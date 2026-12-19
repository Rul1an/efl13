module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0015
public import EFL13.M33Three.PairProofVijfVrij.Part0016
public import EFL13.M33Three.PairProofVijfVrij.Part0019
public import EFL13.M33Three.PairProofVijfVrij.Part0020
public import EFL13.M33Three.PairProofVijfVrij.Part0029
public import EFL13.M33Three.PairProofVijfVrij.Part0030
public import EFL13.M33Three.WordsVijfVrij.Part0016
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms1984 : List Nat := [31, 480, 1537, 6146, 2592, 5152, 3072]
theorem n1984 : Done ms1984 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n1021
  · exact Done.rename 0xca9b876543021 (by decide +kernel) n1237
  · exact Done.rename 0xca9b876540321 (by decide +kernel) n1237
  · exact Done.rename 0xca9b876504321 (by decide +kernel) n1237
  · exact Done.rename 0xca9b875643210 (by decide +kernel) n1321
  · exact Done.rename 0xca9b857643210 (by decide +kernel) n1321
  · exact Done.rename 0xca9b587643210 (by decide +kernel) n1321
def ms1985 : List Nat := [31, 480, 1537, 6146, 2592, 5152, 3076, 4616]
theorem n1985 : Done ms1985 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1985
def ms1986 : List Nat := [31, 480, 1537, 6146, 2592, 5152, 3076]
theorem n1986 : Done ms1986 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9876543021 (by decide +kernel) n1237
  · exact Done.rename 0xacb9876543021 (by decide +kernel) n1936
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1985
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1985
  · exact Done.rename 0xcb9a875643210 (by decide +kernel) n1979
  · exact Done.rename 0xcb9a857643210 (by decide +kernel) n1979
  · exact Done.rename 0xcb9a587643210 (by decide +kernel) n1979
def ms1987 : List Nat := [31, 480, 1537, 6146, 2592, 5152, 3136, 4672]
theorem n1987 : Done ms1987 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1987
def ms1988 : List Nat := [31, 480, 1537, 6146, 2592, 5152, 3136, 4736]
theorem n1988 : Done ms1988 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1988
def ms1989 : List Nat := [31, 480, 1537, 6146, 2592, 5152, 3136]
theorem n1989 : Done ms1989 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9875643210 (by decide +kernel) n1321
  · exact Done.rename 0xbca9875643210 (by decide +kernel) n1979
  · exact Done.rename 0xbca9875642310 (by decide +kernel) n1979
  · exact Done.rename 0xbca9875624310 (by decide +kernel) n1979
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1987
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1988
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1988
def ms1990 : List Nat := [31, 480, 1537, 6146, 2592, 5152]
theorem n1990 : Done ms1990 := by
  apply Done.branch 10 11 [3072, 3076, 3080, 3088, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1984
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1986
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1986
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1986
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1989
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1989
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1989
def ms1991 : List Nat := [31, 480, 1537, 6146, 2592, 5184, 132, 264, 144, 260]
theorem n1991 : Done ms1991 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1991
def ms1992 : List Nat := [31, 480, 1537, 6146, 2592, 5184, 132, 264, 144, 772]
theorem n1992 : Done ms1992 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1992
def ms1993 : List Nat := [31, 480, 1537, 6146, 2592, 5184, 132, 264, 144]
theorem n1993 : Done ms1993 := by
  apply Done.branch 2 8 [260, 772, 1284, 2308, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1991
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1992
  · exact Done.rename 0xbc9a875643210 (by decide +kernel) n1992
  · exact Done.rename 0xa9cb876543201 (by decide +kernel) n1992
  · exact Done.rename 0x9abc875643201 (by decide +kernel) n1992
def ms1994 : List Nat := [31, 480, 1537, 6146, 2592, 5184, 132, 264, 656]
theorem n1994 : Done ms1994 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1994
def ms1995 : List Nat := [31, 480, 1537, 6146, 2592, 5184, 132, 264]
theorem n1995 : Done ms1995 := by
  apply Done.branch 4 7 [144, 656, 1168, 2192, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1993
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1994
  · exact Done.rename 0xbc9a875643210 (by decide +kernel) n1994
  · exact Done.rename 0xa9cb876543201 (by decide +kernel) n1994
  · exact Done.rename 0x9abc875643201 (by decide +kernel) n1994
def ms1996 : List Nat := [31, 480, 1537, 6146, 2592, 5184, 132, 776]
theorem n1996 : Done ms1996 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1996
def ms1997 : List Nat := [31, 480, 1537, 6146, 2592, 5184, 132]
theorem n1997 : Done ms1997 := by
  apply Done.branch 3 8 [264, 776, 1288, 2312, 4360] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1995
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1996
  · exact Done.rename 0xbc9a875643210 (by decide +kernel) n1996
  · exact Done.rename 0xa9cb876543201 (by decide +kernel) n1996
  · exact Done.rename 0x9abc875643201 (by decide +kernel) n1996
def ms1998 : List Nat := [31, 480, 1537, 6146, 2592, 5184, 644]
theorem n1998 : Done ms1998 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1998
def ms1999 : List Nat := [31, 480, 1537, 6146, 2592, 5184]
theorem n1999 : Done ms1999 := by
  apply Done.branch 2 7 [132, 644, 1156, 2180, 4228] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1997
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1998
  · exact Done.rename 0xbc9a875643210 (by decide +kernel) n1998
  · exact Done.rename 0xa9cb876543201 (by decide +kernel) n1998
  · exact Done.rename 0x9abc875643201 (by decide +kernel) n1998
def ms2000 : List Nat := [31, 480, 1537, 6146, 2592]
theorem n2000 : Done ms2000 := by
  apply Done.branch 10 12 [5120, 5124, 5128, 5136, 5152, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xac9b876543210 (by decide +kernel) n1324
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n1982
  · exact Done.rename 0xbc9a876542310 (by decide +kernel) n1982
  · exact Done.rename 0xbc9a876524310 (by decide +kernel) n1982
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1990
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1999
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1999
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1999
def ms2001 : List Nat := [31, 480, 1537, 6146]
theorem n2001 : Done ms2001 := by
  apply Done.branch 9 11 [2560, 2564, 2568, 2576, 2592, 2624, 2688, 2816] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1963
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1983
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1983
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1983
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2000
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n2000
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n2000
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n2000
def ms2002 : List Nat := [31, 480, 1537, 6176, 2560]
theorem n2002 : Done ms2002 := by
  apply Done.branch 10 12 [5120, 5122, 5124, 5128, 5136, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n1037
  · exact Done.rename 0xcab9876543201 (by decide +kernel) n1248
  · exact Done.rename 0xcab9876543021 (by decide +kernel) n1248
  · exact Done.rename 0xcab9876540321 (by decide +kernel) n1248
  · exact Done.rename 0xcab9876504321 (by decide +kernel) n1248
  · exact Done.rename 0xcab9875643210 (by decide +kernel) n1334
  · exact Done.rename 0xcab9857643210 (by decide +kernel) n1334
  · exact Done.rename 0xcab9587643210 (by decide +kernel) n1334
def ms2003 : List Nat := [31, 480, 1537, 6176, 2562, 5184, 3072]
theorem n2003 : Done ms2003 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xca9b876543210 (by decide +kernel) n1030
  · exact Done.rename 0xca9b876543021 (by decide +kernel) n1242
  · exact Done.rename 0xca9b876540321 (by decide +kernel) n1242
  · exact Done.rename 0xca9b876504321 (by decide +kernel) n1242
  · exact Done.rename 0xca9b857643210 (by decide +kernel) n1326
  · exact Done.rename 0xca9b587643210 (by decide +kernel) n1326
def ms2004 : List Nat := [31, 480, 1537, 6176, 2562, 5184, 3076]
theorem n2004 : Done ms2004 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2004
def ms2005 : List Nat := [31, 480, 1537, 6176, 2562, 5184, 3200, 768]
theorem n2005 : Done ms2005 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2005
def ms2006 : List Nat := [31, 480, 1537, 6176, 2562, 5184, 3200, 772]
theorem n2006 : Done ms2006 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2006
def ms2007 : List Nat := [31, 480, 1537, 6176, 2562, 5184, 3200, 4864]
theorem n2007 : Done ms2007 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2007
def ms2008 : List Nat := [31, 480, 1537, 6176, 2562, 5184, 3200]
theorem n2008 : Done ms2008 := by
  apply Done.branch 8 9 [768, 772, 776, 784, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2005
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2006
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n2006
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n2006
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2007
def ms2009 : List Nat := [31, 480, 1537, 6176, 2562, 5184]
theorem n2009 : Done ms2009 := by
  apply Done.branch 10 11 [3072, 3076, 3080, 3088, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2003
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2004
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n2004
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n2004
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2008
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n2008
def ms2010 : List Nat := [31, 480, 1537, 6176, 2562]
theorem n2010 : Done ms2010 := by
  apply Done.branch 10 12 [5120, 5122, 5124, 5128, 5136, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xac9b876543201 (by decide +kernel) n1248
  · exact Done.rename 0xcab9876543201 (by decide +kernel) n1946
  · exact Done.rename 0xcab9876543102 (by decide +kernel) n1982
  · exact Done.rename 0xcab9876541302 (by decide +kernel) n1982
  · exact Done.rename 0xcab9876514302 (by decide +kernel) n1982
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2009
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n2009
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n2009
def ms2011 : List Nat := [31, 480, 1537, 6176, 2624, 5184, 3072]
theorem n2011 : Done ms2011 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n1034
  · exact Done.rename 0xca9b876543201 (by decide +kernel) n1245
  · exact Done.rename 0xca9b876543021 (by decide +kernel) n1245
  · exact Done.rename 0xca9b876540321 (by decide +kernel) n1245
  · exact Done.rename 0xca9b876504321 (by decide +kernel) n1245
  · exact Done.rename 0xc9ab856743210 (by decide +kernel) n1338
  · exact Done.rename 0xc9ab586743210 (by decide +kernel) n1338
def ms2012 : List Nat := [31, 480, 1537, 6176, 2624, 5184, 3074, 4736]
theorem n2012 : Done ms2012 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2012
def ms2013 : List Nat := [31, 480, 1537, 6176, 2624, 5184, 3074]
theorem n2013 : Done ms2013 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9876543201 (by decide +kernel) n1245
  · exact Done.rename 0xacb9876543201 (by decide +kernel) n1943
  · exact Done.rename 0xca9b876543102 (by decide +kernel) n1979
  · exact Done.rename 0xca9b876541302 (by decide +kernel) n1979
  · exact Done.rename 0xca9b876514302 (by decide +kernel) n1979
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2012
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n2012
def ms2014 : List Nat := [31, 480, 1537, 6176, 2624, 5184, 3200, 768]
theorem n2014 : Done ms2014 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2014
def ms2015 : List Nat := [31, 480, 1537, 6176, 2624, 5184, 3200, 770]
theorem n2015 : Done ms2015 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2015
def ms2016 : List Nat := [31, 480, 1537, 6176, 2624, 5184, 3200, 4864]
theorem n2016 : Done ms2016 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2016
def ms2017 : List Nat := [31, 480, 1537, 6176, 2624, 5184, 3200]
theorem n2017 : Done ms2017 := by
  apply Done.branch 8 9 [768, 770, 772, 776, 784, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2014
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2015
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n2015
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n2015
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n2015
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2016
def ms2018 : List Nat := [31, 480, 1537, 6176, 2624, 5184]
theorem n2018 : Done ms2018 := by
  apply Done.branch 10 11 [3072, 3074, 3076, 3080, 3088, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2011
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2013
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n2013
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n2013
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n2013
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2017
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n2017
def ms2019 : List Nat := [31, 480, 1537, 6176, 2624, 5248, 768, 1280, 3072]
theorem n2019 : Done ms2019 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2019
def ms2020 : List Nat := [31, 480, 1537, 6176, 2624, 5248, 768, 1280, 3074]
theorem n2020 : Done ms2020 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2020
def ms2021 : List Nat := [31, 480, 1537, 6176, 2624, 5248, 768, 1280]
theorem n2021 : Done ms2021 := by
  apply Done.branch 10 11 [3072, 3074, 3076, 3080, 3088] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2019
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2020
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n2020
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n2020
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n2020
def ms2022 : List Nat := [31, 480, 1537, 6176, 2624, 5248, 768, 1282]
theorem n2022 : Done ms2022 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2022
def ms2023 : List Nat := [31, 480, 1537, 6176, 2624, 5248, 768, 3328]
theorem n2023 : Done ms2023 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2023
def ms2024 : List Nat := [31, 480, 1537, 6176, 2624, 5248, 768]
theorem n2024 : Done ms2024 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2021
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2022
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n2022
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n2022
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n2022
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2023
def ms2025 : List Nat := [31, 480, 1537, 6176, 2624, 5248, 770]
theorem n2025 : Done ms2025 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2025
def ms2026 : List Nat := [31, 480, 1537, 6176, 2624, 5248, 4864]
theorem n2026 : Done ms2026 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2026
def ms2027 : List Nat := [31, 480, 1537, 6176, 2624, 5248]
theorem n2027 : Done ms2027 := by
  apply Done.branch 8 9 [768, 770, 772, 776, 784, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2024
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2025
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n2025
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n2025
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n2025
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2026
def ms2028 : List Nat := [31, 480, 1537, 6176, 2624]
theorem n2028 : Done ms2028 := by
  apply Done.branch 10 12 [5120, 5122, 5124, 5128, 5136, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xac9b875643210 (by decide +kernel) n1334
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n2009
  · exact Done.rename 0xbc9a876543120 (by decide +kernel) n2009
  · exact Done.rename 0xbc9a876541320 (by decide +kernel) n2009
  · exact Done.rename 0xbc9a876514320 (by decide +kernel) n2009
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2018
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2027
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n2027
def ms2029 : List Nat := [31, 480, 1537, 6176]
theorem n2029 : Done ms2029 := by
  apply Done.branch 9 11 [2560, 2562, 2564, 2568, 2576, 2624, 2688, 2816] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2002
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2010
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n2010
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n2010
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n2010
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2028
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n2028
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n2028
def ms2030 : List Nat := [31, 480, 1537, 6656, 3074, 5124, 520, 2064, 4104]
theorem n2030 : Done ms2030 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2030
def ms2031 : List Nat := [31, 480, 1537, 6656, 3074, 5124, 520, 2064, 4136]
theorem n2031 : Done ms2031 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2031
def ms2032 : List Nat := [31, 480, 1537, 6656, 3074, 5124, 520, 2064]
theorem n2032 : Done ms2032 := by
  apply Done.branch 3 12 [4104, 4136, 4168, 4232, 4360] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2030
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2031
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n2031
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n2031
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n2031
def ms2033 : List Nat := [31, 480, 1537, 6656, 3074, 5124, 520, 2096]
theorem n2033 : Done ms2033 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2033
def ms2034 : List Nat := [31, 480, 1537, 6656, 3074, 5124, 520]
theorem n2034 : Done ms2034 := by
  apply Done.branch 4 11 [2064, 2096, 2128, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2032
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2033
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n2033
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n2033
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n2033
def ms2035 : List Nat := [31, 480, 1537, 6656, 3074, 5124, 552]
theorem n2035 : Done ms2035 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2035
def ms2036 : List Nat := [31, 480, 1537, 6656, 3074, 5124]
theorem n2036 : Done ms2036 := by
  apply Done.branch 3 9 [520, 552, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2034
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2035
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n2035
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n2035
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n2035
def ms2037 : List Nat := [31, 480, 1537, 6656, 3074, 5152, 4100, 4104, 1040, 4112]
theorem n2037 : Done ms2037 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2037
def ms2038 : List Nat := [31, 480, 1537, 6656, 3074, 5152, 4100, 4104, 1040, 4176]
theorem n2038 : Done ms2038 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2038
def ms2039 : List Nat := [31, 480, 1537, 6656, 3074, 5152, 4100, 4104, 1040]
theorem n2039 : Done ms2039 := by
  apply Done.branch 4 12 [4112, 4176, 4240, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2037
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2038
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n2038
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n2038
def ms2040 : List Nat := [31, 480, 1537, 6656, 3074, 5152, 4100, 4104, 1104]
theorem n2040 : Done ms2040 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2040
def ms2041 : List Nat := [31, 480, 1537, 6656, 3074, 5152, 4100, 4104]
theorem n2041 : Done ms2041 := by
  apply Done.branch 4 10 [1040, 1104, 1168, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2039
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2040
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n2040
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n2040
def ms2042 : List Nat := [31, 480, 1537, 6656, 3074, 5152, 4100, 4168]
theorem n2042 : Done ms2042 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2042
def ms2043 : List Nat := [31, 480, 1537, 6656, 3074, 5152, 4100]
theorem n2043 : Done ms2043 := by
  apply Done.branch 3 12 [4104, 4168, 4232, 4360] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2041
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2042
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n2042
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n2042
def ms2044 : List Nat := [31, 480, 1537, 6656, 3074, 5152, 4164]
theorem n2044 : Done ms2044 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2044
def ms2045 : List Nat := [31, 480, 1537, 6656, 3074, 5152]
theorem n2045 : Done ms2045 := by
  apply Done.branch 2 12 [4100, 4164, 4228, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2043
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2044
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n2044
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n2044
def ms2046 : List Nat := [31, 480, 1537, 6656, 3074]
theorem n2046 : Done ms2046 := by
  apply Done.branch 10 12 [5120, 5124, 5128, 5136, 5152, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0x9cab876543210 (by decide +kernel) n1875
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2036
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n2036
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n2036
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2045
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n2045
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n2045
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n2045
def ms2047 : List Nat := [31, 480, 1537, 6656, 3104, 5184, 640, 768]
theorem n2047 : Done ms2047 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2047
end EFLPairProofVijfVrij

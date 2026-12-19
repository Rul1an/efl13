module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0010
public import EFL13.M33Three.PairProofVijfVrij.Part0012
public import EFL13.M33Three.PairProofVijfVrij.Part0013
public import EFL13.M33Three.PairProofVijfVrij.Part0014
public import EFL13.M33Three.WordsVijfVrij.Part0008
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms960 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3136, 4736, 768, 2304]
theorem n960 : Done ms960 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok960
def ms961 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3136, 4736, 768, 2305]
theorem n961 : Done ms961 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok961
def ms962 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3136, 4736, 768]
theorem n962 : Done ms962 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n960
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n961
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n961
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n961
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n961
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n961
def ms963 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3136, 4736, 769]
theorem n963 : Done ms963 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok963
def ms964 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3136, 4736]
theorem n964 : Done ms964 := by
  apply Done.branch 8 9 [768, 769, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n962
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n963
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n963
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n963
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n963
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n963
def ms965 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3136]
theorem n965 : Done ms965 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xa9cb876543210 (by decide +kernel) n915
  · exact Done.rename 0xa9cb876543210 (by decide +kernel) n953
  · exact Done.rename 0xa9cb876543201 (by decide +kernel) n953
  · exact Done.rename 0xa9cb876543021 (by decide +kernel) n953
  · exact Done.rename 0xa9cb876540321 (by decide +kernel) n953
  · exact Done.rename 0xa9cb876504321 (by decide +kernel) n953
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n959
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n964
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n964
def ms966 : List Nat := [31, 480, 1536, 6144, 2560, 5152]
theorem n966 : Done ms966 := by
  apply Done.branch 10 11 [3072, 3073, 3074, 3076, 3080, 3088, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n916
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n954
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n954
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n954
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n954
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n954
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n965
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n965
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n965
def ms967 : List Nat := [31, 480, 1536, 6144, 2560]
theorem n967 : Done ms967 := by
  apply Done.branch 10 12 [5120, 5121, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n771
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n896
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n896
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n896
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n896
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n896
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n966
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n966
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n966
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n966
def ms968 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3072]
theorem n968 : Done ms968 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n644
  · exact Done.rename 0xcb9a876543201 (by decide +kernel) n849
  · exact Done.rename 0xcb9a876543021 (by decide +kernel) n849
  · exact Done.rename 0xcb9a876540321 (by decide +kernel) n849
  · exact Done.rename 0xcb9a876504321 (by decide +kernel) n849
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n932
  · exact Done.rename 0xcb9a875643210 (by decide +kernel) n932
  · exact Done.rename 0xcb9a857643210 (by decide +kernel) n932
  · exact Done.rename 0xcb9a587643210 (by decide +kernel) n932
def ms969 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4610, 36, 72, 144, 260]
theorem n969 : Done ms969 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok969
def ms970 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4610, 36, 72, 144, 772]
theorem n970 : Done ms970 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok970
def ms971 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4610, 36, 72, 144]
theorem n971 : Done ms971 := by
  apply Done.branch 2 8 [260, 772, 1284, 2308, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n969
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n970
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n970
  · exact Done.rename 0xa9cb876543210 (by decide +kernel) n970
  · exact Done.rename 0x9abc876543210 (by decide +kernel) n970
def ms972 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4610, 36, 72, 656]
theorem n972 : Done ms972 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok972
def ms973 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4610, 36, 72]
theorem n973 : Done ms973 := by
  apply Done.branch 4 7 [144, 656, 1168, 2192, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n971
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n972
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n972
  · exact Done.rename 0xa9cb876543210 (by decide +kernel) n972
  · exact Done.rename 0x9abc876543210 (by decide +kernel) n972
def ms974 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4610, 36, 584]
theorem n974 : Done ms974 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok974
def ms975 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4610, 36]
theorem n975 : Done ms975 := by
  apply Done.branch 3 6 [72, 584, 1096, 2120, 4168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n973
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n974
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n974
  · exact Done.rename 0xa9cb876543210 (by decide +kernel) n974
  · exact Done.rename 0x9abc876543210 (by decide +kernel) n974
def ms976 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4610, 548, 520]
theorem n976 : Done ms976 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok976
def ms977 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4610, 548, 584]
theorem n977 : Done ms977 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok977
def ms978 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4610, 548]
theorem n978 : Done ms978 := by
  apply Done.branch 3 9 [520, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n976
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n977
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n977
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n977
def ms979 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4610]
theorem n979 : Done ms979 := by
  apply Done.branch 2 5 [36, 548, 1060, 2084, 4132] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n975
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n978
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n978
  · exact Done.rename 0xa9cb876543210 (by decide +kernel) n978
  · exact Done.rename 0x9abc876543210 (by decide +kernel) n978
def ms980 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4612, 40, 80]
theorem n980 : Done ms980 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok980
def ms981 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4612, 40, 592]
theorem n981 : Done ms981 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok981
def ms982 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4612, 40]
theorem n982 : Done ms982 := by
  apply Done.branch 4 6 [80, 592, 1104, 2128, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n980
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n981
  · exact Done.rename 0xbc9a876543120 (by decide +kernel) n981
  · exact Done.rename 0xa9cb876543120 (by decide +kernel) n981
  · exact Done.rename 0x9abc876543210 (by decide +kernel) n981
def ms983 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4612, 552]
theorem n983 : Done ms983 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok983
def ms984 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4612]
theorem n984 : Done ms984 := by
  apply Done.branch 3 5 [40, 552, 1064, 2088, 4136] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n982
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n983
  · exact Done.rename 0xbc9a876543120 (by decide +kernel) n983
  · exact Done.rename 0xa9cb876543120 (by decide +kernel) n983
  · exact Done.rename 0x9abc876543210 (by decide +kernel) n983
def ms985 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4640, 516, 4104, 528]
theorem n985 : Done ms985 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok985
def ms986 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4640, 516, 4104, 592]
theorem n986 : Done ms986 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok986
def ms987 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4640, 516, 4104]
theorem n987 : Done ms987 := by
  apply Done.branch 4 9 [528, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n985
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n986
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n986
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n986
def ms988 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4640, 516, 4168]
theorem n988 : Done ms988 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok988
def ms989 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4640, 516]
theorem n989 : Done ms989 := by
  apply Done.branch 3 12 [4104, 4168, 4232, 4360] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n987
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n988
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n988
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n988
def ms990 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4640, 580]
theorem n990 : Done ms990 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok990
def ms991 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074, 4640]
theorem n991 : Done ms991 := by
  apply Done.branch 2 9 [516, 580, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n989
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n990
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n990
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n990
def ms992 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3074]
theorem n992 : Done ms992 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9876543201 (by decide +kernel) n849
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n979
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n984
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n984
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n984
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n991
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n991
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n991
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n991
def ms993 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3104, 4640, 66, 132, 264]
theorem n993 : Done ms993 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok993
def ms994 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3104, 4640, 66, 132, 776]
theorem n994 : Done ms994 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok994
def ms995 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3104, 4640, 66, 132]
theorem n995 : Done ms995 := by
  apply Done.branch 3 8 [264, 776, 1288, 2312, 4360] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n993
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n994
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n994
  · exact Done.rename 0xa9cb876543210 (by decide +kernel) n994
  · exact Done.rename 0x9abc876543210 (by decide +kernel) n994
def ms996 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3104, 4640, 66, 644]
theorem n996 : Done ms996 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok996
def ms997 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3104, 4640, 66]
theorem n997 : Done ms997 := by
  apply Done.branch 2 7 [132, 644, 1156, 2180, 4228] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n995
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n996
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n996
  · exact Done.rename 0xa9cb876543210 (by decide +kernel) n996
  · exact Done.rename 0x9abc876543210 (by decide +kernel) n996
def ms998 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3104, 4640, 578, 640]
theorem n998 : Done ms998 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok998
def ms999 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3104, 4640, 578, 644]
theorem n999 : Done ms999 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok999
def ms1000 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3104, 4640, 578]
theorem n1000 : Done ms1000 := by
  apply Done.branch 7 9 [640, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n998
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n999
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n999
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n999
def ms1001 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3104, 4640]
theorem n1001 : Done ms1001 := by
  apply Done.branch 1 6 [66, 578, 1090, 2114, 4162] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n997
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1000
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n1000
  · exact Done.rename 0xa9cb876543210 (by decide +kernel) n1000
  · exact Done.rename 0x9abc876543210 (by decide +kernel) n1000
def ms1002 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3104, 4672, 130, 260]
theorem n1002 : Done ms1002 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1002
def ms1003 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3104, 4672, 130, 772]
theorem n1003 : Done ms1003 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1003
def ms1004 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3104, 4672, 130]
theorem n1004 : Done ms1004 := by
  apply Done.branch 2 8 [260, 772, 1284, 2308, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1002
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1003
  · exact Done.rename 0xbc9a875643210 (by decide +kernel) n1003
  · exact Done.rename 0xa9cb875643210 (by decide +kernel) n1003
  · exact Done.rename 0x9abc876543210 (by decide +kernel) n1003
def ms1005 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3104, 4672, 642]
theorem n1005 : Done ms1005 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1005
def ms1006 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3104, 4672]
theorem n1006 : Done ms1006 := by
  apply Done.branch 1 7 [130, 642, 1154, 2178, 4226] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1004
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1005
  · exact Done.rename 0xbc9a875643210 (by decide +kernel) n1005
  · exact Done.rename 0xa9cb875643210 (by decide +kernel) n1005
  · exact Done.rename 0x9abc876543210 (by decide +kernel) n1005
def ms1007 : List Nat := [31, 480, 1536, 6144, 2561, 5121, 3104]
theorem n1007 : Done ms1007 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n932
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n991
  · exact Done.rename 0xbc9a876543120 (by decide +kernel) n991
  · exact Done.rename 0xbc9a876541320 (by decide +kernel) n991
  · exact Done.rename 0xbc9a876514320 (by decide +kernel) n991
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1001
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1006
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1006
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1006
def ms1008 : List Nat := [31, 480, 1536, 6144, 2561, 5121]
theorem n1008 : Done ms1008 := by
  apply Done.branch 10 11 [3072, 3074, 3076, 3080, 3088, 3104, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n968
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n992
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n992
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n992
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n992
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1007
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1007
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1007
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1007
def ms1009 : List Nat := [31, 480, 1536, 6144, 2561, 5122, 3072]
theorem n1009 : Done ms1009 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9876543201 (by decide +kernel) n693
  · exact Done.rename 0xcb9a876543021 (by decide +kernel) n860
  · exact Done.rename 0xcb9a876540321 (by decide +kernel) n860
  · exact Done.rename 0xcb9a876504321 (by decide +kernel) n860
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n946
  · exact Done.rename 0xcb9a875643210 (by decide +kernel) n946
  · exact Done.rename 0xcb9a857643210 (by decide +kernel) n946
  · exact Done.rename 0xcb9a587643210 (by decide +kernel) n946
def ms1010 : List Nat := [31, 480, 1536, 6144, 2561, 5122, 3076, 4616, 48]
theorem n1010 : Done ms1010 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1010
def ms1011 : List Nat := [31, 480, 1536, 6144, 2561, 5122, 3076, 4616, 560]
theorem n1011 : Done ms1011 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1011
def ms1012 : List Nat := [31, 480, 1536, 6144, 2561, 5122, 3076, 4616]
theorem n1012 : Done ms1012 := by
  apply Done.branch 4 5 [48, 560, 1072, 2096, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1010
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1011
  · exact Done.rename 0xcb9a876541032 (by decide +kernel) n1011
  · exact Done.rename 0xa9cb876542310 (by decide +kernel) n1011
  · exact Done.rename 0x9acb876540132 (by decide +kernel) n1011
def ms1013 : List Nat := [31, 480, 1536, 6144, 2561, 5122, 3076, 4640, 520]
theorem n1013 : Done ms1013 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1013
def ms1014 : List Nat := [31, 480, 1536, 6144, 2561, 5122, 3076, 4640, 584]
theorem n1014 : Done ms1014 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1014
def ms1015 : List Nat := [31, 480, 1536, 6144, 2561, 5122, 3076, 4640]
theorem n1015 : Done ms1015 := by
  apply Done.branch 3 9 [520, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1013
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1014
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1014
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1014
def ms1016 : List Nat := [31, 480, 1536, 6144, 2561, 5122, 3076]
theorem n1016 : Done ms1016 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0x9acb876543021 (by decide +kernel) n860
  · exact Done.rename 0xbca9876543012 (by decide +kernel) n984
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1012
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1012
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1015
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1015
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1015
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1015
def ms1017 : List Nat := [31, 480, 1536, 6144, 2561, 5122, 3104, 4640, 68, 136]
theorem n1017 : Done ms1017 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1017
def ms1018 : List Nat := [31, 480, 1536, 6144, 2561, 5122, 3104, 4640, 68, 648]
theorem n1018 : Done ms1018 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1018
def ms1019 : List Nat := [31, 480, 1536, 6144, 2561, 5122, 3104, 4640, 68]
theorem n1019 : Done ms1019 := by
  apply Done.branch 3 7 [136, 648, 1160, 2184, 4232] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1017
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1018
  · exact Done.rename 0xbc9a876543201 (by decide +kernel) n1018
  · exact Done.rename 0xa9cb876543210 (by decide +kernel) n1018
  · exact Done.rename 0x9abc876543201 (by decide +kernel) n1018
def ms1020 : List Nat := [31, 480, 1536, 6144, 2561, 5122, 3104, 4640, 580]
theorem n1020 : Done ms1020 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1020
def ms1021 : List Nat := [31, 480, 1536, 6144, 2561, 5122, 3104, 4640]
theorem n1021 : Done ms1021 := by
  apply Done.branch 2 6 [68, 580, 1092, 2116, 4164] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1019
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1020
  · exact Done.rename 0xbc9a876543201 (by decide +kernel) n1020
  · exact Done.rename 0xa9cb876543210 (by decide +kernel) n1020
  · exact Done.rename 0x9abc876543201 (by decide +kernel) n1020
def ms1022 : List Nat := [31, 480, 1536, 6144, 2561, 5122, 3104, 4672, 132]
theorem n1022 : Done ms1022 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1022
def ms1023 : List Nat := [31, 480, 1536, 6144, 2561, 5122, 3104, 4672, 644]
theorem n1023 : Done ms1023 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1023
end EFLPairProofVijfVrij

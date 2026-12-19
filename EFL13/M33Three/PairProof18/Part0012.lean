module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof18.Part0006
public import EFL13.M33Three.PairProof18.Part0008
public import EFL13.M33Three.PairProof18.Part0011
public import EFL13.M33Three.Words18.Part0007
@[expose] public section
namespace EFLPairProof18
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms768 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 644, 776, 1029]
theorem n768 : Done ms768 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok768
def ms769 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 644, 776, 1057]
theorem n769 : Done ms769 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok769
def ms770 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 644, 776, 1153]
theorem n770 : Done ms770 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok770
def ms771 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 644, 776]
theorem n771 : Done ms771 := by
  apply Done.branch 0 10 [1025, 1029, 1033, 1057, 1153, 1281] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n767
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n768
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n768
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n769
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n770
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n770
def ms772 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 644, 1288, 2049, 2050]
theorem n772 : Done ms772 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok772
def ms773 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 644, 1288, 2049, 2054]
theorem n773 : Done ms773 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok773
def ms774 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 644, 1288, 2049, 2066]
theorem n774 : Done ms774 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok774
def ms775 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 644, 1288, 2049, 2178]
theorem n775 : Done ms775 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok775
def ms776 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 644, 1288, 2049]
theorem n776 : Done ms776 := by
  apply Done.branch 1 11 [2050, 2054, 2058, 2066, 2178, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n772
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n773
  · exact Done.rename 0xcb9a786542310 (by decide +kernel) n773
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n774
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n775
  · exact Done.rename 0xcb9a786542310 (by decide +kernel) n775
def ms777 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 644, 1288, 2053]
theorem n777 : Done ms777 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok777
def ms778 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 644, 1288, 2081]
theorem n778 : Done ms778 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok778
def ms779 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 644, 1288, 2177]
theorem n779 : Done ms779 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok779
def ms780 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 644, 1288]
theorem n780 : Done ms780 := by
  apply Done.branch 0 11 [2049, 2053, 2057, 2081, 2177, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n776
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n777
  · exact Done.rename 0xcb9a786542310 (by decide +kernel) n777
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n778
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n779
  · exact Done.rename 0xcb9a786542310 (by decide +kernel) n779
def ms781 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 644]
theorem n781 : Done ms781 := by
  apply Done.branch 3 8 [264, 265, 266, 776, 1288, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n734
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n759
  · exact Done.rename 0xcba9786452301 (by decide +kernel) n759
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n771
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n780
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n780
def ms782 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67]
theorem n782 : Done ms782 := by
  apply Done.branch 2 7 [132, 133, 134, 644, 1156, 2180] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n735
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n760
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n760
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n781
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n781
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n781
def ms783 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104]
theorem n783 : Done ms783 := by
  apply Done.branch 0 1 [3, 7, 11, 67, 131, 259, 515, 1027, 2051] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n436
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n550
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n550
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n782
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n782
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n782
  · exact Done.rename 0xc876ba9543210 (by decide +kernel) n782
  · exact Done.rename 0xc867ba9543210 (by decide +kernel) n782
  · exact Done.rename 0xc687ba9543210 (by decide +kernel) n782
end EFLPairProof18

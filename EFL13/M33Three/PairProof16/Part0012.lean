module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof16.Part0008
public import EFL13.M33Three.PairProof16.Part0009
public import EFL13.M33Three.PairProof16.Part0011
public import EFL13.M33Three.Words16.Part0007
@[expose] public section
namespace EFLPairProof16
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms768 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2308, 2049]
theorem n768 : Done ms768 := by
  apply Done.branch 1 8 [258, 266, 274, 290] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n766
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n767
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n767
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n767
def ms769 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2308, 2057]
theorem n769 : Done ms769 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok769
def ms770 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2308, 2177]
theorem n770 : Done ms770 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok770
def ms771 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2308]
theorem n771 : Done ms771 := by
  apply Done.branch 0 11 [2049, 2057, 2065, 2081, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n768
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n769
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n769
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n769
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n770
def ms772 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280]
theorem n772 : Done ms772 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2308, 2312, 2320, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n755
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n762
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n762
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n771
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n771
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n771
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n771
def ms773 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1281, 2050]
theorem n773 : Done ms773 := by
  apply Done.branch 6 11 [2112, 2116, 2120, 2128, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xc6789ab543201 (by decide +kernel) n573
  · exact Done.rename 0xc6789ab543201 (by decide +kernel) n583
  · exact Done.rename 0xc6789ab542301 (by decide +kernel) n583
  · exact Done.rename 0xc6789ab524301 (by decide +kernel) n583
  · exact Done.rename 0xc6789ab254301 (by decide +kernel) n583
def ms774 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1281, 2054]
theorem n774 : Done ms774 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok774
def ms775 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1281, 2114]
theorem n775 : Done ms775 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok775
def ms776 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1281, 2306]
theorem n776 : Done ms776 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok776
def ms777 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1281]
theorem n777 : Done ms777 := by
  apply Done.branch 1 11 [2050, 2054, 2058, 2066, 2082, 2114, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n773
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n774
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n774
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n774
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n774
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n775
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n776
def ms778 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1284, 2305]
theorem n778 : Done ms778 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok778
def ms779 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1284, 2312, 66]
theorem n779 : Done ms779 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok779
def ms780 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1284, 2312, 70]
theorem n780 : Done ms780 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok780
def ms781 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1284, 2312, 82]
theorem n781 : Done ms781 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok781
def ms782 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1284, 2312, 1090]
theorem n782 : Done ms782 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok782
def ms783 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1284, 2312]
theorem n783 : Done ms783 := by
  apply Done.branch 1 6 [66, 70, 74, 82, 98, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n779
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n780
  · exact Done.rename 0xcab9876542310 (by decide +kernel) n780
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n781
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n781
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n782
  · exact Done.rename 0xcab9876542310 (by decide +kernel) n782
def ms784 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1284]
theorem n784 : Done ms784 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2312, 2320, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n771
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n778
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n778
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n783
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n783
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n783
def ms785 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642]
theorem n785 : Done ms785 := by
  apply Done.branch 8 10 [1280, 1281, 1282, 1284, 1288, 1296, 1312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n772
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n777
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n777
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n784
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n784
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n784
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n784
def ms786 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 1154, 2304, 1281, 2054]
theorem n786 : Done ms786 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok786
def ms787 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 1154, 2304, 1281, 2114]
theorem n787 : Done ms787 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok787
def ms788 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 1154, 2304, 1281]
theorem n788 : Done ms788 := by
  apply Done.branch 1 11 [2050, 2054, 2058, 2066, 2082, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xc687ba9543201 (by decide +kernel) n573
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n786
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n786
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n786
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n786
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n787
def ms789 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 1154, 2304]
theorem n789 : Done ms789 := by
  apply Done.branch 0 8 [257, 261, 265, 273, 289, 1281] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcb9a678543210 (by decide +kernel) n574
  · exact Done.rename 0xcb9a678543210 (by decide +kernel) n733
  · exact Done.rename 0xcb9a678542310 (by decide +kernel) n733
  · exact Done.rename 0xcb9a678524310 (by decide +kernel) n733
  · exact Done.rename 0xcb9a678254310 (by decide +kernel) n733
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n788
def ms790 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 1154, 2305, 6, 10, 18]
theorem n790 : Done ms790 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok790
def ms791 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 1154, 2305, 6, 10, 82]
theorem n791 : Done ms791 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok791
def ms792 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 1154, 2305, 6, 10]
theorem n792 : Done ms792 := by
  apply Done.branch 1 4 [18, 82, 274, 530, 2066] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n790
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n791
  · exact Done.rename 0xc9ab678543210 (by decide +kernel) n791
  · exact Done.rename 0xc876ba9543210 (by decide +kernel) n791
  · exact Done.rename 0xc6789ab543210 (by decide +kernel) n791
def ms793 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 1154, 2305, 6, 74]
theorem n793 : Done ms793 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok793
def ms794 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 1154, 2305, 6]
theorem n794 : Done ms794 := by
  apply Done.branch 1 3 [10, 74, 266, 522, 2058] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n792
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n793
  · exact Done.rename 0xc9ab678543210 (by decide +kernel) n793
  · exact Done.rename 0xc876ba9543210 (by decide +kernel) n793
  · exact Done.rename 0xc6789ab543210 (by decide +kernel) n793
def ms795 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 1154, 2305]
theorem n795 : Done ms795 := by
  apply Done.branch 1 2 [6, 70, 262, 518, 2054] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n794
  · exact Done.rename 0xc9ab786543201 (by decide +kernel) n734
  · exact Done.rename 0xcba9687543201 (by decide +kernel) n734
  · exact Done.rename 0xc7869ab543201 (by decide +kernel) n734
  · exact Done.rename 0xc687ba9543201 (by decide +kernel) n734
def ms796 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 1154, 2308, 1281, 2058]
theorem n796 : Done ms796 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok796
def ms797 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 1154, 2308, 1281, 2114]
theorem n797 : Done ms797 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok797
def ms798 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 1154, 2308, 1281]
theorem n798 : Done ms798 := by
  apply Done.branch 1 11 [2050, 2058, 2066, 2082, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xc687ba9543201 (by decide +kernel) n583
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n796
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n796
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n796
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n797
def ms799 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 1154, 2308]
theorem n799 : Done ms799 := by
  apply Done.branch 0 8 [257, 265, 273, 289, 1281] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcb9a678543210 (by decide +kernel) n584
  · exact Done.rename 0xcb9a678542310 (by decide +kernel) n735
  · exact Done.rename 0xcb9a678524310 (by decide +kernel) n735
  · exact Done.rename 0xcb9a678254310 (by decide +kernel) n735
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n798
def ms800 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 1154]
theorem n800 : Done ms800 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2308, 2312, 2320, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n789
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n795
  · exact Done.rename 0xcb9a867543201 (by decide +kernel) n795
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n799
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n799
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n799
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n799
def ms801 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577]
theorem n801 : Done ms801 := by
  apply Done.branch 1 7 [130, 134, 138, 146, 162, 642, 1154, 2178] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n586
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n737
  · exact Done.rename 0xcba9867542301 (by decide +kernel) n737
  · exact Done.rename 0xcba9867524301 (by decide +kernel) n737
  · exact Done.rename 0xcba9867254301 (by decide +kernel) n737
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n785
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n800
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n800
def ms802 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128]
theorem n802 : Done ms802 := by
  apply Done.branch 0 6 [65, 69, 73, 81, 97, 577, 1089, 2113] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n587
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n738
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n738
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n738
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n738
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n801
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n801
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n801
end EFLPairProof16

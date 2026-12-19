module
public import EFL13.HighBoxes.S24E0B031
public import EFL13.Outer8.FreeQuick
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLHighBoxRuns.S24E0
theorem N328 : EFLFreeBox.CoverNode 0 space [20, 36, 48, 80, 144, 96, 160] 5 [(130, 5), (66, 3), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (42, 0), (25, 0), (7, 0)] := by
  exact EFLFreeBox.verify_quick bound sizes 0 [20, 36, 48, 80, 144, 96, 160] 5 [(130, 5), (66, 3), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (42, 0), (25, 0), (7, 0)] (.leaf 1711500041630974141755283757605888151601028677703888 : EFLFreeBox.Cert) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem N329 : EFLFreeBox.CoverNode 0 space [130, 20, 36, 48, 80, 144, 96, 160] 4 [(66, 3), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 130 4 [(66, 3), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N325,N326,N327,N328,True.intro⟩

theorem N330 : EFLFreeBox.CoverNode 0 space [130, 20, 36, 48, 80, 144, 96, 160] 5 [(66, 5), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (42, 0), (25, 0), (7, 0)] := by
  exact EFLFreeBox.verify_quick bound sizes 0 [130, 20, 36, 48, 80, 144, 96, 160] 5 [(66, 5), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (42, 0), (25, 0), (7, 0)] (.fork [.leaf 287471610226309485151406585647047494722662324346922688,.leaf 1731103791166575777072150281839159764643334333925396,.leaf 1690140792759780993240499075486816363495085836466953] : EFLFreeBox.Cert) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem N331 : EFLFreeBox.CoverNode 0 space [66, 130, 20, 36, 48, 80, 144, 96, 160] 4 [(18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 66 4 [(18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N320,N324,N329,N330,True.intro⟩

theorem N332 : EFLFreeBox.CoverNode 0 space [18, 66, 130, 20, 36, 48, 80, 144, 96, 160] 3 [(129, 3), (65, 2), (33, 1), (204, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 18 3 [(129, 3), (65, 2), (33, 1), (204, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N271,N284,N300,N315,N331,True.intro⟩

theorem N333 : EFLFreeBox.CoverNode 0 space [129, 18, 66, 130, 20, 36, 48, 80, 144, 96, 160] 2 [(65, 2), (33, 1), (204, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 129 2 [(65, 2), (33, 1), (204, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N251,N332,True.intro⟩

theorem N334 : EFLFreeBox.CoverNode 0 space [65, 129, 18, 66, 130, 20, 36, 48, 80, 144, 96, 160] 1 [(33, 1), (204, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 65 1 [(33, 1), (204, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N204,N333,True.intro⟩

theorem N335 : EFLFreeBox.CoverNode 0 space [33, 65, 129, 18, 66, 130, 20, 36, 48, 80, 144, 96, 160] 0 [(204, 0), (42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 33 0 [(204, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N139,N334,True.intro⟩

theorem N336 : EFLFreeBox.CoverNode 0 space [204, 33, 65, 129, 18, 66, 130, 20, 36, 48, 80, 144, 96, 160] 0 [(42, 0), (25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 204 0 [(42, 0), (25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N335,True.intro⟩

theorem N337 : EFLFreeBox.CoverNode 0 space [42, 204, 33, 65, 129, 18, 66, 130, 20, 36, 48, 80, 144, 96, 160] 0 [(25, 0), (7, 0)] := by
  apply EFLFreeBox.node_split 42 0 [(25, 0), (7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N336,True.intro⟩

theorem N338 : EFLFreeBox.CoverNode 0 space [25, 42, 204, 33, 65, 129, 18, 66, 130, 20, 36, 48, 80, 144, 96, 160] 0 [(7, 0)] := by
  apply EFLFreeBox.node_split 25 0 [(7, 0)] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N337,True.intro⟩

theorem N339 : EFLFreeBox.CoverNode 0 space [7, 25, 42, 204, 33, 65, 129, 18, 66, 130, 20, 36, 48, 80, 144, 96, 160] 0 [] := by
  apply EFLFreeBox.node_split 7 0 [] [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N338,True.intro⟩

theorem all : EFLFreeBox.CoverNode 0 space space 0 [] := N339

end EFLHighBoxRuns.S24E0

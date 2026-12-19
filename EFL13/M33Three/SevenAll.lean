module
public import EFL13.M33Three.SevenLinks0P0
public import EFL13.M33Three.SevenLinks1P0
public import EFL13.M33Three.SevenLinks2P0
public import EFL13.M33Three.SevenLinks3P0
public import EFL13.M33Three.SevenLinks3P1
public import EFL13.M33Three.SevenLinks4P0
public import EFL13.M33Three.SevenLinks4P1
public import EFL13.M33Three.SevenLinks4P2
public import EFL13.M33Three.SevenLinks4P3
public import EFL13.M33Three.SevenLinks5P0
public import EFL13.M33Three.SevenLinks5P1
public import EFL13.M33Three.SevenLinks5P2
public import EFL13.M33Three.SevenLinks6P0
public import EFL13.M33Three.SevenLinks6P1
public import EFL13.M33Three.SevenLinks6P2
public import EFL13.M33Three.SevenLinks6P3
@[expose] public section
namespace EFL13M33Three.Seven
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem norm0 : Normal 0 layer0 := start
theorem norm1 : Normal 1 layer1 := by
  apply grow norm0
  intro x hx
  simp only [layer0,List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  · exact step0_0
theorem norm2 : Normal 2 layer2 := by
  apply grow norm1
  intro x hx
  simp only [layer1,List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  · exact step1_0
theorem norm3 : Normal 3 layer3 := by
  apply grow norm2
  intro x hx
  simp only [layer2,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact step2_0
  · exact step2_1
theorem norm4 : Normal 4 layer4 := by
  apply grow norm3
  intro x hx
  simp only [layer3,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact step3_0
  · exact step3_1
  · exact step3_2
  · exact step3_3
theorem norm5 : Normal 5 layer5 := by
  apply grow norm4
  intro x hx
  simp only [layer4,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact step4_0
  · exact step4_1
  · exact step4_2
  · exact step4_3
  · exact step4_4
  · exact step4_5
  · exact step4_6
  · exact step4_7
  · exact step4_8
  · exact step4_9
  · exact step4_10
theorem norm6 : Normal 6 layer6 := by
  apply grow norm5
  intro x hx
  simp only [layer5,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact step5_0
  · exact step5_1
  · exact step5_2
  · exact step5_3
  · exact step5_4
  · exact step5_5
  · exact step5_6
  · exact step5_7
  · exact step5_8
  · exact step5_9
  · exact step5_10
  · exact step5_11
  · exact step5_12
  · exact step5_13
  · exact step5_14
  · exact step5_15
  · exact step5_16
  · exact step5_17
  · exact step5_18
theorem norm7 : Normal 7 layer7 := by
  apply grow norm6
  intro x hx
  simp only [layer6,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact step6_26
  · exact step6_27
  · exact step6_28
  · exact step6_29
  · exact step6_30
  · exact step6_31
  · exact step6_32
end EFL13M33Three.Seven

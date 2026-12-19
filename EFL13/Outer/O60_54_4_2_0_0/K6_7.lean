module
public import EFL13.Outer.FastFinal
public import EFL13.Outer.OuterFinal
public import EFL13.Outer.O60_54_4_2_0_0.D6_7
@[expose] public section
namespace EFLOuter.O60_54_4_2_0_0
open EFLOuter

theorem k6_7_0 : D6_7_0.all finalOK = true := by
  apply quickFinal_sound
  decide +kernel

theorem k6_7_1 : D6_7_1.all finalOK = true := by
  apply quickFinal_sound
  decide +kernel

theorem k6_7_2 : D6_7_2.all finalOK = true := by
  apply quickFinal_sound
  decide +kernel

theorem k6_7_3 : D6_7_3.all finalOK = true := by
  apply quickFinal_sound
  decide +kernel

theorem k6_7 : D6_7.all finalOK = true := by
  simp only [D6_7, Tab.all, k6_7_0, k6_7_1, k6_7_2, k6_7_3, Bool.and_self]

end EFLOuter.O60_54_4_2_0_0

module
public import EFL13.Outer.FastFinal
public import EFL13.Outer.OuterFinal
public import EFL13.Outer.O60_54_4_2_0_0.D6_3
@[expose] public section
namespace EFLOuter.O60_54_4_2_0_0
open EFLOuter

theorem k6_3_0 : D6_3_0.all finalOK = true := by
  apply quickFinal_sound
  decide +kernel

theorem k6_3_1 : D6_3_1.all finalOK = true := by
  apply quickFinal_sound
  decide +kernel

theorem k6_3_2 : D6_3_2.all finalOK = true := by
  apply quickFinal_sound
  decide +kernel

theorem k6_3_3 : D6_3_3.all finalOK = true := by
  apply quickFinal_sound
  decide +kernel

theorem k6_3 : D6_3.all finalOK = true := by
  simp only [D6_3, Tab.all, k6_3_0, k6_3_1, k6_3_2, k6_3_3, Bool.and_self]

end EFLOuter.O60_54_4_2_0_0

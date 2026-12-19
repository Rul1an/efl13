module
public import EFL13.Outer.FastFinal
public import EFL13.Outer.OuterFinal
public import EFL13.Outer.O60_54_4_2_0_0.D6_6
@[expose] public section
namespace EFLOuter.O60_54_4_2_0_0
open EFLOuter

theorem k6_6_0 : D6_6_0.all finalOK = true := by
  apply quickFinal_sound
  decide +kernel

theorem k6_6_1 : D6_6_1.all finalOK = true := by
  apply quickFinal_sound
  decide +kernel

theorem k6_6_2 : D6_6_2.all finalOK = true := by
  apply quickFinal_sound
  decide +kernel

theorem k6_6_3 : D6_6_3.all finalOK = true := by
  apply quickFinal_sound
  decide +kernel

theorem k6_6 : D6_6.all finalOK = true := by
  simp only [D6_6, Tab.all, k6_6_0, k6_6_1, k6_6_2, k6_6_3, Bool.and_self]

end EFLOuter.O60_54_4_2_0_0

module
public import EFL13.Outer.FastFinal
public import EFL13.Outer.OuterFinal
public import EFL13.Outer.O60_54_4_2_0_0.D6_0
@[expose] public section
namespace EFLOuter.O60_54_4_2_0_0
open EFLOuter

theorem k6_0_0 : D6_0_0.all finalOK = true := by
  apply quickFinal_sound
  decide +kernel

theorem k6_0_1 : D6_0_1.all finalOK = true := by
  apply quickFinal_sound
  decide +kernel

theorem k6_0_2 : D6_0_2.all finalOK = true := by
  apply quickFinal_sound
  decide +kernel

theorem k6_0_3 : D6_0_3.all finalOK = true := by
  apply quickFinal_sound
  decide +kernel

theorem k6_0 : D6_0.all finalOK = true := by
  simp only [D6_0, Tab.all, k6_0_0, k6_0_1, k6_0_2, k6_0_3, Bool.and_self]

end EFLOuter.O60_54_4_2_0_0

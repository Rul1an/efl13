module
public import EFL13.Outer.FastFinal
public import EFL13.Outer.OuterFinal
public import EFL13.Outer.O60_54_4_2_0_0.D6_2
@[expose] public section
namespace EFLOuter.O60_54_4_2_0_0
open EFLOuter

theorem k6_2_0 : D6_2_0.all finalOK = true := by
  apply quickFinal_sound
  decide +kernel

theorem k6_2_1 : D6_2_1.all finalOK = true := by
  apply quickFinal_sound
  decide +kernel

theorem k6_2_2 : D6_2_2.all finalOK = true := by
  apply quickFinal_sound
  decide +kernel

theorem k6_2_3 : D6_2_3.all finalOK = true := by
  apply quickFinal_sound
  decide +kernel

theorem k6_2 : D6_2.all finalOK = true := by
  simp only [D6_2, Tab.all, k6_2_0, k6_2_1, k6_2_2, k6_2_3, Bool.and_self]

end EFLOuter.O60_54_4_2_0_0

module
public import EFL13.Outer.OuterFinal
public import EFL13.Outer.O56_51_4_0_0_1.D5_0
@[expose] public section
namespace EFLOuter.O56_51_4_0_0_1
open EFLOuter

theorem k5_0_0 : D5_0_0.all finalOK = true := by decide +kernel

theorem k5_0_1 : D5_0_1.all finalOK = true := by decide +kernel

theorem k5_0 : D5_0.all finalOK = true := by
  simp only [D5_0, Tab.all, k5_0_0, k5_0_1, Bool.and_self]

end EFLOuter.O56_51_4_0_0_1

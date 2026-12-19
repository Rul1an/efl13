module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_119
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_119_0 : D9_119_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_119_1 : D9_119_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_119_2 : D9_119_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_119_3 : D9_119_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_119 : D9_119.all EFLTable.quickFinal = true := by
  simp only [D9_119, EFLTable.Tab.all, k9_119_0, k9_119_1, k9_119_2, k9_119_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0

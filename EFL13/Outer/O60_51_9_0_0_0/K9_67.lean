module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_67
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_67_0 : D9_67_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_67_1 : D9_67_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_67_2 : D9_67_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_67_3 : D9_67_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_67 : D9_67.all EFLTable.quickFinal = true := by
  simp only [D9_67, EFLTable.Tab.all, k9_67_0, k9_67_1, k9_67_2, k9_67_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0

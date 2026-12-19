module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_247
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_247_0 : D9_247_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_247_1 : D9_247_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_247_2 : D9_247_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_247_3 : D9_247_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_247 : D9_247.all EFLTable.quickFinal = true := by
  simp only [D9_247, EFLTable.Tab.all, k9_247_0, k9_247_1, k9_247_2, k9_247_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0

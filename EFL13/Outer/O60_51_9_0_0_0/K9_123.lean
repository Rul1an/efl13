module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_123
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_123_0 : D9_123_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_123_1 : D9_123_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_123_2 : D9_123_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_123_3 : D9_123_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_123 : D9_123.all EFLTable.quickFinal = true := by
  simp only [D9_123, EFLTable.Tab.all, k9_123_0, k9_123_1, k9_123_2, k9_123_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0

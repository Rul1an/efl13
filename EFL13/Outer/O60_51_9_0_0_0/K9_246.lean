module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_246
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_246_0 : D9_246_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_246_1 : D9_246_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_246_2 : D9_246_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_246_3 : D9_246_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_246 : D9_246.all EFLTable.quickFinal = true := by
  simp only [D9_246, EFLTable.Tab.all, k9_246_0, k9_246_1, k9_246_2, k9_246_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0

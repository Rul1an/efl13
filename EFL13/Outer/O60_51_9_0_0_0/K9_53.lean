module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_53
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_53_0 : D9_53_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_53_1 : D9_53_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_53_2 : D9_53_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_53_3 : D9_53_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_53 : D9_53.all EFLTable.quickFinal = true := by
  simp only [D9_53, EFLTable.Tab.all, k9_53_0, k9_53_1, k9_53_2, k9_53_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0

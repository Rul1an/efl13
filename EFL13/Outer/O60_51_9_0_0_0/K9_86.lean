module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_86
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_86_0 : D9_86_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_86_1 : D9_86_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_86_2 : D9_86_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_86_3 : D9_86_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_86 : D9_86.all EFLTable.quickFinal = true := by
  simp only [D9_86, EFLTable.Tab.all, k9_86_0, k9_86_1, k9_86_2, k9_86_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0

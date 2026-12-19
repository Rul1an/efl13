module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_192
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_192_0 : D9_192_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_192_1 : D9_192_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_192_2 : D9_192_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_192_3 : D9_192_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_192 : D9_192.all EFLTable.quickFinal = true := by
  simp only [D9_192, EFLTable.Tab.all, k9_192_0, k9_192_1, k9_192_2, k9_192_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0

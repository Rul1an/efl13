module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_248
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_248_0 : D9_248_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_248_1 : D9_248_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_248_2 : D9_248_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_248_3 : D9_248_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_248 : D9_248.all EFLTable.quickFinal = true := by
  simp only [D9_248, EFLTable.Tab.all, k9_248_0, k9_248_1, k9_248_2, k9_248_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0

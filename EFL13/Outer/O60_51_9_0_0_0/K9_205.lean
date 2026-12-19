module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_205
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_205_0 : D9_205_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_205_1 : D9_205_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_205_2 : D9_205_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_205_3 : D9_205_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_205 : D9_205.all EFLTable.quickFinal = true := by
  simp only [D9_205, EFLTable.Tab.all, k9_205_0, k9_205_1, k9_205_2, k9_205_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0

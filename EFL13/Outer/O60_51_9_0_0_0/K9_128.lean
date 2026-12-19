module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_128
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_128_0 : D9_128_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_128_1 : D9_128_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_128_2 : D9_128_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_128_3 : D9_128_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_128 : D9_128.all EFLTable.quickFinal = true := by
  simp only [D9_128, EFLTable.Tab.all, k9_128_0, k9_128_1, k9_128_2, k9_128_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0

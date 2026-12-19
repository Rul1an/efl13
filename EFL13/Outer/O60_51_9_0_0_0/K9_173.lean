module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_173
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_173_0 : D9_173_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_173_1 : D9_173_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_173_2 : D9_173_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_173_3 : D9_173_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_173 : D9_173.all EFLTable.quickFinal = true := by
  simp only [D9_173, EFLTable.Tab.all, k9_173_0, k9_173_1, k9_173_2, k9_173_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0

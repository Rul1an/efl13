module
public import EFL13.Outer.Small
public import EFL13.Outer.O60_51_9_0_0_0.D9_144
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k9_144_0 : D9_144_0.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_144_1 : D9_144_1.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_144_2 : D9_144_2.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_144_3 : D9_144_3.all EFLTable.quickFinal = true := by decide +kernel

theorem k9_144 : D9_144.all EFLTable.quickFinal = true := by
  simp only [D9_144, EFLTable.Tab.all, k9_144_0, k9_144_1, k9_144_2, k9_144_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0

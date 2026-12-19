module
import all Mathlib.Data.List.Sort
public import EFL13.Outer.Fast
public import EFL13.Outer.OuterFinal
public import EFL13.Outer.O63_57_5_1_0_0.D3_0
public import EFL13.Outer.O63_57_5_1_0_0.T4
@[expose] public section
namespace EFLOuter.O63_57_5_1_0_0
open EFLOuter

theorem k3_0_0 : D3_0_0.all (parentOK T4 3) = true := by
  rw [← fastParent_eq]
  decide +kernel

theorem k3_0_1 : D3_0_1.all (parentOK T4 3) = true := by
  rw [← fastParent_eq]
  decide +kernel

theorem k3_0 : D3_0.all (parentOK T4 3) = true := by
  simp only [D3_0, Tab.all, k3_0_0, k3_0_1, Bool.and_self]

end EFLOuter.O63_57_5_1_0_0

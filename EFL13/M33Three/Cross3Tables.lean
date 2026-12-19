module
public import EFL13.M33Three.Cross3DualBlock0
public import EFL13.M33Three.Cross3DualBlock1
public import EFL13.M33Three.Cross3DualBlock2
public import EFL13.M33Three.Cross3DualBlock3
public import EFL13.M33Three.Cross3DualBlock4
public import EFL13.M33Three.Cross3DualBlock5
public import EFL13.M33Three.Cross3CoreBlock0
public import EFL13.M33Three.Cross3CoreBlock1
public import EFL13.M33Three.Cross3CoreBlock2
public import EFL13.M33Three.Cross3CoreBlock3
public import EFL13.M33Three.Cross3CoreBlock4
public import EFL13.M33Three.Cross3CoreBlock5
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
open EFL13M33Three.Cross.Norm
theorem supplyDual : DoubleTables := by
  intro t h
  obtain ⟨b,h,k⟩ := List.mem_flatten.mp h
  rcases List.mem_cons.mp h with e|h
  · subst b; exact blockDual0 _ k
  rcases List.mem_cons.mp h with e|h
  · subst b; exact blockDual1 _ k
  rcases List.mem_cons.mp h with e|h
  · subst b; exact blockDual2 _ k
  rcases List.mem_cons.mp h with e|h
  · subst b; exact blockDual3 _ k
  rcases List.mem_cons.mp h with e|h
  · subst b; exact blockDual4 _ k
  rcases List.mem_cons.mp h with e|h
  · subst b; exact blockDual5 _ k
  simp at h
theorem supplyCore : CoreTables := by
  intro t h
  change t ∈ [coreList0, coreList1, coreList2, coreList3, coreList4, coreList5].flatten at h
  obtain ⟨b,h,k⟩ := List.mem_flatten.mp h
  rcases List.mem_cons.mp h with e|h
  · subst b; exact blockCore0 _ k
  rcases List.mem_cons.mp h with e|h
  · subst b; exact blockCore1 _ k
  rcases List.mem_cons.mp h with e|h
  · subst b; exact blockCore2 _ k
  rcases List.mem_cons.mp h with e|h
  · subst b; exact blockCore3 _ k
  rcases List.mem_cons.mp h with e|h
  · subst b; exact blockCore4 _ k
  rcases List.mem_cons.mp h with e|h
  · subst b; exact blockCore5 _ k
  simp at h
end EFL13M33Three.Cross.Grid.Frame

module
public import EFL13.M33Three.Quad99Root38
public import EFL13.M33Three.Quad99Root40
public import EFL13.M33Three.Quad99Root43
public import EFL13.M33Three.Quad99Root44
public import EFL13.M33Three.Quad99Root45
public import EFL13.M33Three.Quad99Root46
public import EFL13.M33Three.Quad99Root49
public import EFL13.M33Three.Quad99Root50
public import EFL13.M33Three.Quad99Root52
public import EFL13.M33Three.Quad99Root53
public import EFL13.M33Three.Quad99Root56
public import EFL13.M33Three.Quad99Root57
public import EFL13.M33Three.Quad99Root60
public import EFL13.M33Three.QuadWeightedRoots
@[expose] public section
namespace EFLTwoQuadTypes
open EFL13M33Three EFL13M33Stars
theorem strict_colours : ∀ s ∈ colourTargets true, CoreSol (decoded s) := by
  have table : colourTargets true = [roots1[38],roots1[40],roots1[43],roots1[44],roots1[45],roots1[46],roots1[49],roots1[50],roots1[52],roots1[53],roots1[56],roots1[57],roots1[60]] := by decide +kernel
  rw [table]
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact colour38
  · exact colour40
  · exact colour43
  · exact colour44
  · exact colour45
  · exact colour46
  · exact colour49
  · exact colour50
  · exact colour52
  · exact colour53
  · exact colour56
  · exact colour57
  · exact colour60
end EFLTwoQuadTypes

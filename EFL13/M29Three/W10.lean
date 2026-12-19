module
public import EFL13.M29Three.V10_00
public import EFL13.M29Three.V10_01
public import EFL13.M29Three.V10_02
@[expose] public section
namespace EFLM29Three.W10
open EFLM29Three.Check EFLM29Three.Geometry
open EFLM30Two.Transport (Sol)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open EFLM29Three.A10
def edges : List EFLM34Overlap.Edge := [(0,7),(0,8),(1,8),(1,9),(2,9),(3,9),(4,9),(5,9),(6,9)]
def parts : List (List Nat) := [EFLM29Three.V10_00.a0,EFLM29Three.V10_00.a1,EFLM29Three.V10_00.a2,EFLM29Three.V10_00.a3,EFLM29Three.V10_01.a4,EFLM29Three.V10_01.a5,EFLM29Three.V10_01.a6,EFLM29Three.V10_01.a7,EFLM29Three.V10_02.a8]
theorem all_shapes : GraphOK (EFLM34Overlap.family edges) := by
  have eq : EFLM34Overlap.family edges = EFLRestColours.rawFamily es := by decide +kernel
  rw [eq];apply apply_space es (by decide +kernel) qs f o (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply join es o f qs parts (by decide +kernel)
  simp only [parts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨EFLM29Three.V10_00.c0,EFLM29Three.V10_00.c1,EFLM29Three.V10_00.c2,EFLM29Three.V10_00.c3,EFLM29Three.V10_01.c4,EFLM29Three.V10_01.c5,EFLM29Three.V10_01.c6,EFLM29Three.V10_01.c7,EFLM29Three.V10_02.c8,True.intro⟩
end EFLM29Three.W10

module
public import EFL13.M29Three.V19_00
public import EFL13.M29Three.V19_01
public import EFL13.M29Three.V19_02
public import EFL13.M29Three.V19_03
public import EFL13.M29Three.V19_04
public import EFL13.M29Three.V19_05
@[expose] public section
namespace EFLM29Three.W19
open EFLM29Three.Check EFLM29Three.Geometry
open EFLM30Two.Transport (Sol)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open EFLM29Three.A19
def edges : List EFLM34Overlap.Edge := [(0,9),(1,9),(2,9),(3,10),(4,10),(5,10),(6,10),(7,10),(8,10)]
def parts : List (List Nat) := [EFLM29Three.V19_00.a0,EFLM29Three.V19_00.a1,EFLM29Three.V19_00.a2,EFLM29Three.V19_00.a3,EFLM29Three.V19_01.a4,EFLM29Three.V19_01.a5,EFLM29Three.V19_01.a6,EFLM29Three.V19_01.a7,EFLM29Three.V19_02.a8,EFLM29Three.V19_02.a9,EFLM29Three.V19_02.a10,EFLM29Three.V19_02.a11,EFLM29Three.V19_03.a12,EFLM29Three.V19_03.a13,EFLM29Three.V19_03.a14,EFLM29Three.V19_03.a15,EFLM29Three.V19_04.a16,EFLM29Three.V19_04.a17,EFLM29Three.V19_04.a18,EFLM29Three.V19_04.a19,EFLM29Three.V19_05.a20]
theorem all_shapes : GraphOK (EFLM34Overlap.family edges) := by
  have eq : EFLM34Overlap.family edges = EFLRestColours.rawFamily es := by decide +kernel
  rw [eq];apply apply_space es (by decide +kernel) qs f o (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply join es o f qs parts (by decide +kernel)
  simp only [parts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨EFLM29Three.V19_00.c0,EFLM29Three.V19_00.c1,EFLM29Three.V19_00.c2,EFLM29Three.V19_00.c3,EFLM29Three.V19_01.c4,EFLM29Three.V19_01.c5,EFLM29Three.V19_01.c6,EFLM29Three.V19_01.c7,EFLM29Three.V19_02.c8,EFLM29Three.V19_02.c9,EFLM29Three.V19_02.c10,EFLM29Three.V19_02.c11,EFLM29Three.V19_03.c12,EFLM29Three.V19_03.c13,EFLM29Three.V19_03.c14,EFLM29Three.V19_03.c15,EFLM29Three.V19_04.c16,EFLM29Three.V19_04.c17,EFLM29Three.V19_04.c18,EFLM29Three.V19_04.c19,EFLM29Three.V19_05.c20,True.intro⟩
end EFLM29Three.W19

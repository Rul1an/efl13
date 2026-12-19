module
public import EFL13.M29Three.V27_00
public import EFL13.M29Three.V27_01
public import EFL13.M29Three.V27_02
public import EFL13.M29Three.V27_03
public import EFL13.M29Three.V27_04
public import EFL13.M29Three.V27_05
public import EFL13.M29Three.V27_06
public import EFL13.M29Three.V27_07
public import EFL13.M29Three.V27_08
@[expose] public section
namespace EFLM29Three.W27
open EFLM29Three.Check EFLM29Three.Geometry
open EFLM30Two.Transport (Sol)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open EFLM29Three.A27
def edges : List EFLM34Overlap.Edge := [(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(6,11),(7,11),(8,11)]
def parts : List (List Nat) := [EFLM29Three.V27_00.a0,EFLM29Three.V27_00.a1,EFLM29Three.V27_00.a2,EFLM29Three.V27_00.a3,EFLM29Three.V27_01.a4,EFLM29Three.V27_01.a5,EFLM29Three.V27_01.a6,EFLM29Three.V27_01.a7,EFLM29Three.V27_02.a8,EFLM29Three.V27_02.a9,EFLM29Three.V27_02.a10,EFLM29Three.V27_02.a11,EFLM29Three.V27_03.a12,EFLM29Three.V27_03.a13,EFLM29Three.V27_03.a14,EFLM29Three.V27_03.a15,EFLM29Three.V27_04.a16,EFLM29Three.V27_04.a17,EFLM29Three.V27_04.a18,EFLM29Three.V27_04.a19,EFLM29Three.V27_05.a20,EFLM29Three.V27_05.a21,EFLM29Three.V27_05.a22,EFLM29Three.V27_05.a23,EFLM29Three.V27_06.a24,EFLM29Three.V27_06.a25,EFLM29Three.V27_06.a26,EFLM29Three.V27_06.a27,EFLM29Three.V27_07.a28,EFLM29Three.V27_07.a29,EFLM29Three.V27_07.a30,EFLM29Three.V27_07.a31,EFLM29Three.V27_08.a32]
theorem all_shapes : GraphOK (EFLM34Overlap.family edges) := by
  have eq : EFLM34Overlap.family edges = EFLRestColours.rawFamily es := by decide +kernel
  rw [eq];apply apply_space es (by decide +kernel) qs f o (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply join es o f qs parts (by decide +kernel)
  simp only [parts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨EFLM29Three.V27_00.c0,EFLM29Three.V27_00.c1,EFLM29Three.V27_00.c2,EFLM29Three.V27_00.c3,EFLM29Three.V27_01.c4,EFLM29Three.V27_01.c5,EFLM29Three.V27_01.c6,EFLM29Three.V27_01.c7,EFLM29Three.V27_02.c8,EFLM29Three.V27_02.c9,EFLM29Three.V27_02.c10,EFLM29Three.V27_02.c11,EFLM29Three.V27_03.c12,EFLM29Three.V27_03.c13,EFLM29Three.V27_03.c14,EFLM29Three.V27_03.c15,EFLM29Three.V27_04.c16,EFLM29Three.V27_04.c17,EFLM29Three.V27_04.c18,EFLM29Three.V27_04.c19,EFLM29Three.V27_05.c20,EFLM29Three.V27_05.c21,EFLM29Three.V27_05.c22,EFLM29Three.V27_05.c23,EFLM29Three.V27_06.c24,EFLM29Three.V27_06.c25,EFLM29Three.V27_06.c26,EFLM29Three.V27_06.c27,EFLM29Three.V27_07.c28,EFLM29Three.V27_07.c29,EFLM29Three.V27_07.c30,EFLM29Three.V27_07.c31,EFLM29Three.V27_08.c32,True.intro⟩
end EFLM29Three.W27

module
public import EFL13.M29Three.V17_00
public import EFL13.M29Three.V17_01
public import EFL13.M29Three.V17_02
public import EFL13.M29Three.V17_03
public import EFL13.M29Three.V17_04
public import EFL13.M29Three.V17_05
public import EFL13.M29Three.V17_06
public import EFL13.M29Three.V17_07
public import EFL13.M29Three.V17_08
public import EFL13.M29Three.V17_09
public import EFL13.M29Three.V17_10
public import EFL13.M29Three.V17_11
@[expose] public section
namespace EFLM29Three.W17
open EFLM29Three.Check EFLM29Three.Geometry
open EFLM30Two.Transport (Sol)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open EFLM29Three.A17
def edges : List EFLM34Overlap.Edge := [(0,9),(1,10),(2,10),(3,10),(4,10),(5,10),(6,10),(7,10),(8,10)]
def parts : List (List Nat) := [EFLM29Three.V17_00.a0,EFLM29Three.V17_00.a1,EFLM29Three.V17_00.a2,EFLM29Three.V17_00.a3,EFLM29Three.V17_01.a4,EFLM29Three.V17_01.a5,EFLM29Three.V17_01.a6,EFLM29Three.V17_01.a7,EFLM29Three.V17_02.a8,EFLM29Three.V17_02.a9,EFLM29Three.V17_02.a10,EFLM29Three.V17_02.a11,EFLM29Three.V17_03.a12,EFLM29Three.V17_03.a13,EFLM29Three.V17_03.a14,EFLM29Three.V17_03.a15,EFLM29Three.V17_04.a16,EFLM29Three.V17_04.a17,EFLM29Three.V17_04.a18,EFLM29Three.V17_04.a19,EFLM29Three.V17_05.a20,EFLM29Three.V17_05.a21,EFLM29Three.V17_05.a22,EFLM29Three.V17_05.a23,EFLM29Three.V17_06.a24,EFLM29Three.V17_06.a25,EFLM29Three.V17_06.a26,EFLM29Three.V17_06.a27,EFLM29Three.V17_07.a28,EFLM29Three.V17_07.a29,EFLM29Three.V17_07.a30,EFLM29Three.V17_07.a31,EFLM29Three.V17_08.a32,EFLM29Three.V17_08.a33,EFLM29Three.V17_08.a34,EFLM29Three.V17_08.a35,EFLM29Three.V17_09.a36,EFLM29Three.V17_09.a37,EFLM29Three.V17_09.a38,EFLM29Three.V17_09.a39,EFLM29Three.V17_10.a40,EFLM29Three.V17_10.a41,EFLM29Three.V17_10.a42,EFLM29Three.V17_10.a43,EFLM29Three.V17_11.a44,EFLM29Three.V17_11.a45,EFLM29Three.V17_11.a46]
theorem all_shapes : GraphOK (EFLM34Overlap.family edges) := by
  have eq : EFLM34Overlap.family edges = EFLRestColours.rawFamily es := by decide +kernel
  rw [eq];apply apply_space es (by decide +kernel) qs f o (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply join es o f qs parts (by decide +kernel)
  simp only [parts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨EFLM29Three.V17_00.c0,EFLM29Three.V17_00.c1,EFLM29Three.V17_00.c2,EFLM29Three.V17_00.c3,EFLM29Three.V17_01.c4,EFLM29Three.V17_01.c5,EFLM29Three.V17_01.c6,EFLM29Three.V17_01.c7,EFLM29Three.V17_02.c8,EFLM29Three.V17_02.c9,EFLM29Three.V17_02.c10,EFLM29Three.V17_02.c11,EFLM29Three.V17_03.c12,EFLM29Three.V17_03.c13,EFLM29Three.V17_03.c14,EFLM29Three.V17_03.c15,EFLM29Three.V17_04.c16,EFLM29Three.V17_04.c17,EFLM29Three.V17_04.c18,EFLM29Three.V17_04.c19,EFLM29Three.V17_05.c20,EFLM29Three.V17_05.c21,EFLM29Three.V17_05.c22,EFLM29Three.V17_05.c23,EFLM29Three.V17_06.c24,EFLM29Three.V17_06.c25,EFLM29Three.V17_06.c26,EFLM29Three.V17_06.c27,EFLM29Three.V17_07.c28,EFLM29Three.V17_07.c29,EFLM29Three.V17_07.c30,EFLM29Three.V17_07.c31,EFLM29Three.V17_08.c32,EFLM29Three.V17_08.c33,EFLM29Three.V17_08.c34,EFLM29Three.V17_08.c35,EFLM29Three.V17_09.c36,EFLM29Three.V17_09.c37,EFLM29Three.V17_09.c38,EFLM29Three.V17_09.c39,EFLM29Three.V17_10.c40,EFLM29Three.V17_10.c41,EFLM29Three.V17_10.c42,EFLM29Three.V17_10.c43,EFLM29Three.V17_11.c44,EFLM29Three.V17_11.c45,EFLM29Three.V17_11.c46,True.intro⟩
end EFLM29Three.W17

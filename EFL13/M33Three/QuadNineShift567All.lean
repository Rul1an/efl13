module
public import EFL13.M33Three.QuadNineShift567C000
public import EFL13.M33Three.QuadNineShift567C011
public import EFL13.M33Three.QuadNineShift567C022
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X567
open Cells
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384
def targets : PairList := [([10, 36, 80, 384], [12, 34, 144, 320]), ([10, 36, 80, 384], [12, 48, 130, 320]), ([10, 36, 80, 384], [12, 66, 144, 288]), ([10, 36, 80, 384], [20, 34, 136, 320]), ([10, 36, 80, 384], [20, 40, 130, 320]), ([10, 36, 80, 384], [34, 68, 136, 272]), ([10, 36, 80, 384], [34, 68, 144, 264]), ([10, 36, 80, 384], [34, 72, 132, 272]), ([10, 36, 80, 384], [40, 66, 132, 272]), ([10, 36, 80, 384], [40, 68, 130, 272]), ([10, 36, 80, 384], [40, 68, 144, 258]), ([10, 36, 80, 384], [48, 68, 130, 264]), ([34, 68, 136, 272], [10, 36, 80, 384]), ([34, 68, 136, 272], [10, 36, 144, 320]), ([34, 68, 136, 272], [10, 48, 132, 320]), ([34, 68, 136, 272], [10, 80, 132, 288]), ([34, 68, 136, 272], [18, 36, 72, 384]), ([34, 68, 136, 272], [18, 40, 132, 320]), ([34, 68, 136, 272], [18, 72, 132, 288]), ([34, 68, 136, 272], [36, 66, 144, 264]), ([34, 68, 136, 272], [36, 72, 144, 258]), ([34, 68, 136, 272], [36, 80, 130, 264]), ([34, 68, 136, 272], [40, 80, 130, 260]), ([34, 68, 136, 272], [40, 80, 132, 258])]
theorem boardOK : ∀ q ∈ targets, square W (tickets base W) (pool base W) 1 q = true := by
  intro q h
  rw [longEq,shortEq]
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact entry0
  · exact entry1
  · exact entry2
  · exact entry3
  · exact entry4
  · exact entry5
  · exact entry6
  · exact entry7
  · exact entry8
  · exact entry9
  · exact entry10
  · exact entry11
  · exact entry12
  · exact entry13
  · exact entry14
  · exact entry15
  · exact entry16
  · exact entry17
  · exact entry18
  · exact entry19
  · exact entry20
  · exact entry21
  · exact entry22
  · exact entry23
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X567

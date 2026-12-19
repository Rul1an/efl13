module
public import EFL13.M33Three.QuadNineShift135C000
public import EFL13.M33Three.QuadNineShift135C012
public import EFL13.M33Three.QuadNineShift135C024
public import EFL13.M33Three.QuadNineShift135C036
public import EFL13.M33Three.QuadNineShift135C048
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
open Cells
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384
def targets : PairList := [([12, 18, 96, 384], [20, 66, 136, 288]), ([12, 18, 96, 384], [36, 66, 136, 272]), ([12, 18, 96, 384], [36, 72, 130, 272]), ([12, 18, 96, 384], [36, 80, 130, 264]), ([12, 48, 66, 384], [18, 36, 136, 320]), ([12, 48, 66, 384], [18, 68, 136, 288]), ([12, 48, 66, 384], [18, 72, 132, 288]), ([12, 48, 66, 384], [20, 72, 130, 288]), ([12, 48, 66, 384], [36, 72, 130, 272]), ([12, 48, 66, 384], [36, 80, 130, 264]), ([12, 48, 130, 320], [18, 68, 160, 264]), ([12, 48, 192, 258], [20, 66, 136, 288]), ([12, 66, 144, 288], [18, 36, 72, 384]), ([12, 66, 144, 288], [18, 36, 136, 320]), ([12, 66, 144, 288], [18, 36, 192, 264]), ([12, 66, 144, 288], [18, 68, 160, 264]), ([12, 66, 144, 288], [18, 96, 136, 260]), ([12, 66, 144, 288], [20, 72, 160, 258]), ([12, 66, 144, 288], [20, 96, 130, 264]), ([12, 66, 144, 288], [20, 96, 136, 258]), ([12, 66, 144, 288], [36, 72, 130, 272]), ([12, 66, 144, 288], [48, 68, 136, 258]), ([12, 66, 144, 288], [48, 72, 130, 260]), ([12, 66, 144, 288], [48, 72, 132, 258]), ([12, 66, 160, 272], [36, 80, 130, 264]), ([12, 66, 160, 272], [36, 80, 136, 258]), ([12, 66, 160, 272], [48, 68, 136, 258]), ([12, 80, 160, 258], [18, 96, 132, 264]), ([12, 96, 144, 258], [18, 72, 132, 288]), ([20, 66, 136, 288], [12, 18, 96, 384]), ([20, 66, 136, 288], [12, 48, 130, 320]), ([20, 66, 136, 288], [12, 48, 192, 258]), ([20, 66, 136, 288], [12, 80, 160, 258]), ([20, 66, 136, 288], [12, 96, 144, 258]), ([20, 66, 136, 288], [36, 72, 130, 272]), ([20, 66, 136, 288], [36, 72, 144, 258]), ([20, 66, 136, 288], [36, 80, 130, 264]), ([20, 66, 160, 264], [12, 96, 144, 258]), ([36, 66, 136, 272], [12, 18, 96, 384]), ([36, 66, 136, 272], [12, 18, 160, 320]), ([36, 66, 136, 272], [12, 18, 192, 288]), ([36, 66, 136, 272], [12, 48, 130, 320]), ([36, 66, 136, 272], [12, 48, 192, 258]), ([36, 66, 136, 272], [12, 80, 130, 288]), ([36, 66, 136, 272], [12, 80, 160, 258]), ([36, 66, 136, 272], [12, 96, 144, 258]), ([36, 66, 136, 272], [18, 96, 132, 264]), ([36, 66, 136, 272], [20, 72, 130, 288]), ([36, 66, 136, 272], [20, 72, 160, 258]), ([36, 66, 136, 272], [48, 68, 130, 264]), ([36, 66, 136, 272], [48, 72, 130, 260]), ([36, 66, 136, 272], [48, 72, 132, 258]), ([36, 66, 144, 264], [18, 68, 136, 288]), ([36, 66, 144, 264], [18, 72, 132, 288]), ([36, 66, 144, 264], [18, 72, 160, 260]), ([36, 66, 144, 264], [20, 96, 136, 258])]
theorem boardOK : ∀ q ∈ targets, square W (tickets base W) (pool base W) 1 q = true := by
  intro q h
  rw [longEq,shortEq]
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact entry24
  · exact entry25
  · exact entry26
  · exact entry27
  · exact entry28
  · exact entry29
  · exact entry30
  · exact entry31
  · exact entry32
  · exact entry33
  · exact entry34
  · exact entry35
  · exact entry36
  · exact entry37
  · exact entry38
  · exact entry39
  · exact entry40
  · exact entry41
  · exact entry42
  · exact entry43
  · exact entry44
  · exact entry45
  · exact entry46
  · exact entry47
  · exact entry48
  · exact entry49
  · exact entry50
  · exact entry51
  · exact entry52
  · exact entry53
  · exact entry54
  · exact entry55
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X135

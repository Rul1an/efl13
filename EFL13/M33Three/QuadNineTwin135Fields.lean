module
public import EFL13.M33Three.QuadNineTwin135P000
public import EFL13.M33Three.QuadNineTwin135P003
public import EFL13.M33Three.QuadNineTwin135P004
public import EFL13.M33Three.QuadNineTwin135P005
public import EFL13.M33Three.QuadNineTwin135P007
public import EFL13.M33Three.QuadNineTwin135P008
public import EFL13.M33Three.QuadNineTwin135P009
public import EFL13.M33Three.QuadNineTwin135P011
public import EFL13.M33Three.QuadNineTwin135P012
public import EFL13.M33Three.QuadNineTwin135P013
public import EFL13.M33Three.QuadNineTwin135P014
public import EFL13.M33Three.QuadNineTwin135P016
public import EFL13.M33Three.QuadNineTwin135P018
public import EFL13.M33Three.QuadNineTwin135P020
public import EFL13.M33Three.QuadNineTwin135P022
public import EFL13.M33Three.QuadNineTwin135P023
public import EFL13.M33Three.QuadNineTwin135P024
public import EFL13.M33Three.QuadNineTwin135P025
public import EFL13.M33Three.QuadNineTwin135P026
public import EFL13.M33Three.QuadNineTwin135P029
public import EFL13.M33Three.QuadNineTwin135P032
public import EFL13.M33Three.QuadNineTwin135P034
public import EFL13.M33Three.QuadNineTwin135P038
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patches : List (List ℕ × List (List ℕ)) := [patch0,patch1,patch2,patch3,patch4,patch5,patch6,patch7,patch8,patch9,patch10,patch11,patch12,patch13,patch14,patch15,patch16,patch17,patch18,patch19,patch20,patch21,patch22,patch23,patch24,patch25,patch26,patch27,patch28,patch29,patch30,patch31,patch32,patch33,patch34,patch35,patch36,patch37,patch38,patch39]
theorem patches_ok : ∀ t ∈ patches, t.2.all (fun u => Twin.verify W (pool base W) 1 (t.1,u)) = true := by
  rw [shortEq]
  intro t h
  simp only [patches,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact half0
  · exact half1
  · exact half2
  · exact half3
  · exact half4
  · exact half5
  · exact half6
  · exact half7
  · exact half8
  · exact half9
  · exact half10
  · exact half11
  · exact half12
  · exact half13
  · exact half14
  · exact half15
  · exact half16
  · exact half17
  · exact half18
  · exact half19
  · exact half20
  · exact half21
  · exact half22
  · exact half23
  · exact half24
  · exact half25
  · exact half26
  · exact half27
  · exact half28
  · exact half29
  · exact half30
  · exact half31
  · exact half32
  · exact half33
  · exact half34
  · exact half35
  · exact half36
  · exact half37
  · exact half38
  · exact half39
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X135

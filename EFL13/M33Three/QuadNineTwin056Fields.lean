module
public import EFL13.M33Three.QuadNineTwin056P000
public import EFL13.M33Three.QuadNineTwin056P001
public import EFL13.M33Three.QuadNineTwin056P002
public import EFL13.M33Three.QuadNineTwin056P003
public import EFL13.M33Three.QuadNineTwin056P004
public import EFL13.M33Three.QuadNineTwin056P005
public import EFL13.M33Three.QuadNineTwin056P006
public import EFL13.M33Three.QuadNineTwin056P007
public import EFL13.M33Three.QuadNineTwin056P008
public import EFL13.M33Three.QuadNineTwin056P009
public import EFL13.M33Three.QuadNineTwin056P010
public import EFL13.M33Three.QuadNineTwin056P011
public import EFL13.M33Three.QuadNineTwin056P012
public import EFL13.M33Three.QuadNineTwin056P013
public import EFL13.M33Three.QuadNineTwin056P014
public import EFL13.M33Three.QuadNineTwin056P015
public import EFL13.M33Three.QuadNineTwin056P016
public import EFL13.M33Three.QuadNineTwin056P017
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patches : List (List ℕ × List (List ℕ)) := [patch0,patch1,patch2,patch3,patch4,patch5,patch6,patch7,patch8,patch9,patch10,patch11,patch12,patch13,patch14,patch15,patch16,patch17]
theorem patches_ok : ∀ t ∈ patches, t.2.all (fun u => Twin.verify W (pool base W) 2 (t.1,u)) = true := by
  rw [shortEq]
  intro t h
  simp only [patches,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X056

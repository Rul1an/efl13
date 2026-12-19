module
public import EFL13.M33Three.QuadNineNineBank
public import EFL13.M33Three.QuadNinePack
@[expose] public section

namespace EFL13M33Three.QuadNine.NineRows
open Finset EFLOuter
open EFL13Geometry (Family)

def longOK (k : ℕ) (js : List Job) : Bool :=
  (gen [] 9 (2*k) 511).all fun m =>
    (partitions k m).all fun r =>
      js.any fun j => rootCheck j.1 (jobShade j).val r

theorem longOK_sound {k : ℕ} {js : List Job} (h : longOK k js = true)
    {A : Family} (row : Row firstNine A) (size : A.card = k) :
    ∃ j ∈ js, Rainbow (label j.1) (jobShade j) A := by
  obtain ⟨r,hr,shape,_⟩ := allRows_cover k A row size
  obtain ⟨m,hm,part⟩ := List.mem_flatMap.mp hr
  obtain ⟨j,hj,good⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h m hm) r part)
  exact ⟨j,hj,rootRain shape good⟩

end EFL13M33Three.QuadNine.NineRows

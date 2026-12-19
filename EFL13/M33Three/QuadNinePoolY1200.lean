module
public import EFL13.M33Three.QuadNineCheck7
public import EFL13.M33Three.QuadNinePoolFast
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork7.PoolY1200
open LL Finset
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
def roots : Rep := [7, 25, 42, 76, 112, 146, 164, 193, 276, 289, 322, 392]
def groups : List Fork := []
def c0 (a : ℕ) : Shade :=
  if a == 7 then 6 else
  if a == 25 then 7 else
  if a == 42 then 3 else
  if a == 76 then 8 else
  if a == 112 then 1 else
  if a == 146 then 8 else
  if a == 164 then 2 else
  if a == 193 then 3 else
  if a == 276 then 0 else
  if a == 289 then 8 else
  if a == 322 then 2 else
  if a == 392 then 1 else
  0
def w0 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,0),(2,1),(3,2),(5,7),(6,6),(7,5),(8,4)} else
  if i = 1 then {(0,1),(1,7),(2,5),(5,6),(6,0),(7,4),(8,3)} else
  if i = 2 then {(0,0),(2,3),(4,2),(5,5),(6,4),(7,7),(8,6)} else
  if i = 3 then {(0,2),(3,0),(4,3),(5,4),(6,5),(7,6),(8,7)} else
  ∅
theorem ok0 : OK roots [] c0 w0 := Fast.ok_fast (by decide +kernel)
theorem solved : Universal roots := by
  apply universal (gs := groups) (by decide +kernel)
  intro B h
  rw [show paths groups = [[]] by decide +kernel] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact ⟨_,_,ok0⟩
end EFL13M33Three.QuadNine.Fork7.PoolY1200

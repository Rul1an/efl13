module
public import EFL13.M33Three.QuadNineCheck7
public import EFL13.M33Three.QuadNinePoolFast
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork7.PoolY1000
open LL Finset
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
def roots : Rep := [7, 73, 112, 152, 162, 196, 276, 296, 322, 385]
def groups : List Fork := []
def c0 (a : ℕ) : Shade :=
  if a == 7 then 7 else
  if a == 73 then 5 else
  if a == 112 then 6 else
  if a == 152 then 8 else
  if a == 162 then 2 else
  if a == 196 then 3 else
  if a == 276 then 0 else
  if a == 296 then 3 else
  if a == 322 then 8 else
  if a == 385 then 1 else
  if a == 10 then 0 else
  if a == 12 then 1 else
  if a == 17 then 2 else
  if a == 18 then 3 else
  if a == 33 then 4 else
  if a == 36 then 5 else
  0
def w0 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,1),(2,2),(3,6),(4,7),(6,0),(7,5),(8,4)} else
  if i = 1 then {(0,0),(1,6),(3,2),(5,7),(6,1),(7,4),(8,5)} else
  if i = 2 then {(0,3),(1,4),(3,7),(4,5),(5,1),(7,0),(8,6)} else
  if i = 3 then {(1,5),(2,4),(4,1),(5,0),(6,2),(7,6),(8,7)} else
  ∅
theorem ok0 : OK roots [] c0 w0 := Fast.ok_fast (by decide +kernel)
theorem solved : Universal roots := by
  apply universal (gs := groups) (by decide +kernel)
  intro B h
  rw [show paths groups = [[]] by decide +kernel] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact ⟨_,_,ok0⟩
end EFL13M33Three.QuadNine.Fork7.PoolY1000

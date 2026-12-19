module
public import EFL13.M33Three.QuadNineCheck7
public import EFL13.M33Three.QuadNinePoolFast
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork7.PoolY1100
open LL Finset
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
def roots : Rep := [26, 44, 73, 112, 145, 162, 196, 276, 289, 322, 392]
def groups : List Fork := []
def c0 (a : ℕ) : Shade :=
  if a == 26 then 6 else
  if a == 44 then 7 else
  if a == 73 then 8 else
  if a == 112 then 4 else
  if a == 145 then 3 else
  if a == 162 then 8 else
  if a == 196 then 0 else
  if a == 276 then 8 else
  if a == 289 then 2 else
  if a == 322 then 3 else
  if a == 392 then 1 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  0
def w0 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,7),(3,3),(4,2),(5,1),(6,6),(7,5),(8,4)} else
  if i = 1 then {(0,6),(2,3),(3,0),(4,1),(6,7),(7,4),(8,5)} else
  if i = 2 then {(0,5),(1,4),(3,2),(5,0),(6,1),(7,7),(8,6)} else
  if i = 3 then {(0,4),(1,1),(4,0),(5,3),(6,5),(7,6),(8,7)} else
  ∅
theorem ok0 : OK roots [] c0 w0 := Fast.ok_fast (by decide +kernel)
theorem solved : Universal roots := by
  apply universal (gs := groups) (by decide +kernel)
  intro B h
  rw [show paths groups = [[]] by decide +kernel] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact ⟨_,_,ok0⟩
end EFL13M33Three.QuadNine.Fork7.PoolY1100

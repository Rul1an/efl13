module
public import EFL13.M33Three.QuadNineCheck7
public import EFL13.M33Three.QuadNinePoolFast
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork7.PoolY1003
open LL Finset
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
def roots : Rep := [67, 88, 100, 133, 138, 176, 268, 274, 289, 448]
def groups : List Fork := []
def c0 (a : ℕ) : Shade :=
  if a == 67 then 8 else
  if a == 88 then 7 else
  if a == 100 then 6 else
  if a == 133 then 4 else
  if a == 138 then 3 else
  if a == 176 then 8 else
  if a == 268 then 2 else
  if a == 274 then 1 else
  if a == 289 then 3 else
  if a == 448 then 0 else
  if a == 6 then 0 else
  if a == 9 then 1 else
  if a == 17 then 2 else
  if a == 20 then 3 else
  if a == 34 then 4 else
  if a == 40 then 5 else
  0
def w0 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,7),(1,6),(3,0),(5,2),(6,1),(7,5),(8,4)} else
  if i = 1 then {(0,6),(1,2),(2,7),(5,0),(6,4),(7,1),(8,5)} else
  if i = 2 then {(0,0),(1,5),(4,4),(5,1),(6,2),(7,7),(8,6)} else
  if i = 3 then {(0,5),(2,1),(3,4),(4,0),(6,3),(7,6),(8,7)} else
  ∅
theorem ok0 : OK roots [] c0 w0 := Fast.ok_fast (by decide +kernel)
theorem solved : Universal roots := by
  apply universal (gs := groups) (by decide +kernel)
  intro B h
  rw [show paths groups = [[]] by decide +kernel] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact ⟨_,_,ok0⟩
end EFL13M33Three.QuadNine.Fork7.PoolY1003

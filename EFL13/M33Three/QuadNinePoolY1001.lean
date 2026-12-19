module
public import EFL13.M33Three.QuadNineCheck7
public import EFL13.M33Three.QuadNinePoolFast
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork7.PoolY1001
open LL Finset
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
def roots : Rep := [38, 82, 104, 140, 176, 193, 280, 289, 324, 386]
def groups : List Fork := []
def c0 (a : ℕ) : Shade :=
  if a == 38 then 7 else
  if a == 82 then 6 else
  if a == 104 then 5 else
  if a == 140 then 8 else
  if a == 176 then 0 else
  if a == 193 then 3 else
  if a == 280 then 1 else
  if a == 289 then 8 else
  if a == 324 then 0 else
  if a == 386 then 2 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 9 then 2 else
  if a == 10 then 3 else
  if a == 17 then 4 else
  if a == 20 then 5 else
  0
def w0 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,6),(1,1),(3,7),(5,3),(6,2),(7,5),(8,4)} else
  if i = 1 then {(0,7),(2,6),(3,0),(4,2),(5,4),(7,1),(8,5)} else
  if i = 2 then {(0,5),(1,4),(2,3),(5,2),(6,1),(7,7),(8,6)} else
  if i = 3 then {(1,5),(2,2),(3,4),(4,3),(5,1),(7,6),(8,7)} else
  ∅
theorem ok0 : OK roots [] c0 w0 := Fast.ok_fast (by decide +kernel)
theorem solved : Universal roots := by
  apply universal (gs := groups) (by decide +kernel)
  intro B h
  rw [show paths groups = [[]] by decide +kernel] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact ⟨_,_,ok0⟩
end EFL13M33Three.QuadNine.Fork7.PoolY1001

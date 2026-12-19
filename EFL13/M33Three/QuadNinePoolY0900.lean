module
public import EFL13.M33Three.QuadNineCheck7
public import EFL13.M33Three.QuadNinePoolFast
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork7.PoolY0900
open LL Finset
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
def roots : Rep := [7, 88, 98, 148, 168, 268, 274, 289, 448]
def groups : List Fork := [(9, 36, 48)]
def c0 (a : ℕ) : Shade :=
  if a == 7 then 8 else
  if a == 88 then 8 else
  if a == 98 then 6 else
  if a == 148 then 4 else
  if a == 168 then 5 else
  if a == 268 then 2 else
  if a == 274 then 0 else
  if a == 289 then 7 else
  if a == 448 then 3 else
  if a == 9 then 0 else
  if a == 10 then 1 else
  if a == 17 then 2 else
  if a == 36 then 0 else
  if a == 48 then 3 else
  if a == 65 then 4 else
  if a == 68 then 5 else
  if a == 129 then 6 else
  if a == 130 then 7 else
  0
def w0 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,1),(1,3),(2,6),(3,7),(4,5),(6,0),(8,4)} else
  if i = 1 then {(0,3),(1,2),(2,1),(3,6),(5,4),(6,7),(8,5)} else
  if i = 2 then {(1,5),(2,3),(3,4),(4,7),(5,2),(6,1),(8,6)} else
  if i = 3 then {(0,5),(1,4),(2,7),(3,3),(4,6),(5,1),(6,2)} else
  ∅
theorem ok0 : OK roots [(9, 36)] c0 w0 := Fast.ok_fast (by decide +kernel)
def c1 (a : ℕ) : Shade :=
  if a == 7 then 8 else
  if a == 88 then 8 else
  if a == 98 then 6 else
  if a == 148 then 4 else
  if a == 168 then 5 else
  if a == 268 then 2 else
  if a == 274 then 3 else
  if a == 289 then 1 else
  if a == 448 then 0 else
  if a == 9 then 0 else
  if a == 10 then 1 else
  if a == 17 then 2 else
  if a == 36 then 3 else
  if a == 48 then 0 else
  if a == 65 then 4 else
  if a == 68 then 5 else
  if a == 129 then 6 else
  if a == 130 then 7 else
  0
def w1 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,3),(1,0),(2,6),(4,5),(5,7),(6,1),(8,4)} else
  if i = 1 then {(1,4),(3,6),(4,1),(5,2),(6,7),(7,3),(8,5)} else
  if i = 2 then {(0,7),(1,5),(2,1),(3,3),(5,4),(6,2),(8,6)} else
  if i = 3 then {(0,5),(1,2),(2,0),(3,4),(4,6),(6,3),(8,7)} else
  ∅
theorem ok1 : OK roots [(9, 48)] c1 w1 := Fast.ok_fast (by decide +kernel)
theorem solved : Universal roots := by
  apply universal (gs := groups) (by decide +kernel)
  intro B h
  rw [show paths groups = [[(9, 36)], [(9, 48)]] by decide +kernel] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact ⟨_,_,ok0⟩
  · exact ⟨_,_,ok1⟩
end EFL13M33Three.QuadNine.Fork7.PoolY0900

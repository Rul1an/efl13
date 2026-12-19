module
public import EFL13.M33Three.QuadNineCheck7
public import EFL13.M33Three.QuadNinePoolFast
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork7.PoolY0911
open LL Finset
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
def roots : Rep := [88, 97, 138, 176, 196, 276, 296, 322, 385]
def groups : List Fork := [(3, 12, 36)]
def c0 (a : ℕ) : Shade :=
  if a == 88 then 2 else
  if a == 97 then 5 else
  if a == 138 then 4 else
  if a == 176 then 3 else
  if a == 196 then 8 else
  if a == 276 then 6 else
  if a == 296 then 8 else
  if a == 322 then 1 else
  if a == 385 then 2 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 12 then 0 else
  if a == 17 then 4 else
  if a == 18 then 5 else
  if a == 34 then 6 else
  if a == 36 then 7 else
  0
def w0 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,3),(2,5),(3,7),(5,1),(6,6),(7,0),(8,4)} else
  if i = 1 then {(0,6),(3,5),(4,7),(5,4),(6,0),(7,1),(8,3)} else
  if i = 2 then {(1,7),(2,3),(3,6),(4,1),(5,2),(6,4),(8,0)} else
  if i = 3 then {(0,7),(2,4),(3,1),(4,0),(6,3),(7,6),(8,5)} else
  ∅
theorem ok0 : OK roots [(3, 12)] c0 w0 := Fast.ok_fast (by decide +kernel)
def c1 (a : ℕ) : Shade :=
  if a == 88 then 7 else
  if a == 97 then 6 else
  if a == 138 then 5 else
  if a == 176 then 1 else
  if a == 196 then 8 else
  if a == 276 then 3 else
  if a == 296 then 8 else
  if a == 322 then 1 else
  if a == 385 then 2 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 12 then 4 else
  if a == 17 then 5 else
  if a == 18 then 6 else
  if a == 34 then 7 else
  if a == 36 then 0 else
  0
def w1 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,7),(2,6),(3,2),(5,5),(6,3),(7,0),(8,4)} else
  if i = 1 then {(1,3),(2,7),(3,6),(5,2),(6,0),(7,4),(8,5)} else
  if i = 2 then {(0,4),(2,5),(3,1),(4,0),(6,2),(7,7),(8,6)} else
  if i = 3 then {(1,4),(3,0),(4,2),(5,3),(6,5),(7,6),(8,7)} else
  ∅
theorem ok1 : OK roots [(3, 36)] c1 w1 := Fast.ok_fast (by decide +kernel)
theorem solved : Universal roots := by
  apply universal (gs := groups) (by decide +kernel)
  intro B h
  rw [show paths groups = [[(3, 12)], [(3, 36)]] by decide +kernel] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact ⟨_,_,ok0⟩
  · exact ⟨_,_,ok1⟩
end EFL13M33Three.QuadNine.Fork7.PoolY0911

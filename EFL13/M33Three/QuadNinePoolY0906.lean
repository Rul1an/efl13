module
public import EFL13.M33Three.QuadNineCheck7
public import EFL13.M33Three.QuadNinePoolFast
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork7.PoolY0906
open LL Finset
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
def roots : Rep := [28, 98, 138, 164, 208, 274, 296, 324, 385]
def groups : List Fork := [(6, 9, 17)]
def c0 (a : ℕ) : Shade :=
  if a == 28 then 8 else
  if a == 98 then 8 else
  if a == 138 then 4 else
  if a == 164 then 6 else
  if a == 208 then 2 else
  if a == 274 then 1 else
  if a == 296 then 3 else
  if a == 324 then 0 else
  if a == 385 then 8 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 2 else
  if a == 17 then 3 else
  if a == 33 then 4 else
  if a == 48 then 5 else
  if a == 65 then 6 else
  if a == 72 then 7 else
  0
def w0 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,7),(1,6),(2,5),(3,1),(4,0),(7,3),(8,4)} else
  if i = 1 then {(1,7),(3,6),(4,4),(5,2),(6,3),(7,0),(8,5)} else
  if i = 2 then {(1,5),(2,3),(3,0),(5,1),(6,4),(7,7),(8,6)} else
  if i = 3 then {(0,5),(1,3),(2,4),(4,6),(5,0),(6,1),(8,7)} else
  ∅
theorem ok0 : OK roots [(6, 9)] c0 w0 := Fast.ok_fast (by decide +kernel)
def c1 (a : ℕ) : Shade :=
  if a == 28 then 8 else
  if a == 98 then 8 else
  if a == 138 then 5 else
  if a == 164 then 0 else
  if a == 208 then 1 else
  if a == 274 then 3 else
  if a == 296 then 6 else
  if a == 324 then 4 else
  if a == 385 then 8 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 17 then 2 else
  if a == 33 then 4 else
  if a == 48 then 5 else
  if a == 65 then 6 else
  if a == 72 then 7 else
  0
def w1 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,7),(1,4),(2,5),(3,1),(4,6),(6,2),(8,0)} else
  if i = 1 then {(1,6),(2,3),(3,2),(4,7),(6,0),(7,4),(8,5)} else
  if i = 2 then {(0,5),(3,4),(4,0),(5,1),(6,3),(7,7),(8,2)} else
  if i = 3 then {(1,1),(3,0),(4,4),(5,2),(6,5),(7,6),(8,7)} else
  ∅
theorem ok1 : OK roots [(6, 17)] c1 w1 := Fast.ok_fast (by decide +kernel)
theorem solved : Universal roots := by
  apply universal (gs := groups) (by decide +kernel)
  intro B h
  rw [show paths groups = [[(6, 9)], [(6, 17)]] by decide +kernel] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact ⟨_,_,ok0⟩
  · exact ⟨_,_,ok1⟩
end EFL13M33Three.QuadNine.Fork7.PoolY0906

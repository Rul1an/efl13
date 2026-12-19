module
public import EFL13.M33Three.QuadNineCheck7
public import EFL13.M33Three.QuadNinePoolFast
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork7.PoolY0907
open LL Finset
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
def roots : Rep := [52, 76, 137, 146, 224, 280, 289, 322, 388]
def groups : List Fork := [(5, 10, 34)]
def c0 (a : ℕ) : Shade :=
  if a == 52 then 8 else
  if a == 76 then 4 else
  if a == 137 then 7 else
  if a == 146 then 6 else
  if a == 224 then 1 else
  if a == 280 then 0 else
  if a == 289 then 2 else
  if a == 322 then 8 else
  if a == 388 then 3 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 10 then 1 else
  if a == 17 then 3 else
  if a == 34 then 4 else
  if a == 40 then 5 else
  if a == 65 then 6 else
  if a == 80 then 7 else
  0
def w0 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,3),(2,6),(3,2),(5,7),(6,0),(7,5),(8,4)} else
  if i = 1 then {(0,4),(2,7),(3,6),(4,1),(5,0),(6,3),(8,5)} else
  if i = 2 then {(0,5),(1,7),(4,4),(5,3),(6,2),(7,0),(8,6)} else
  if i = 3 then {(1,5),(2,0),(3,3),(4,2),(5,6),(7,4),(8,7)} else
  ∅
theorem ok0 : OK roots [(5, 10)] c0 w0 := Fast.ok_fast (by decide +kernel)
def c1 (a : ℕ) : Shade :=
  if a == 52 then 8 else
  if a == 76 then 4 else
  if a == 137 then 8 else
  if a == 146 then 5 else
  if a == 224 then 2 else
  if a == 280 then 1 else
  if a == 289 then 3 else
  if a == 322 then 8 else
  if a == 388 then 0 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 10 then 3 else
  if a == 17 then 4 else
  if a == 34 then 1 else
  if a == 40 then 5 else
  if a == 65 then 6 else
  if a == 80 then 7 else
  0
def w1 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,7),(1,6),(2,5),(5,0),(6,1),(7,3),(8,4)} else
  if i = 1 then {(0,2),(1,7),(2,6),(4,3),(6,0),(7,4),(8,5)} else
  if i = 2 then {(0,5),(1,4),(3,0),(4,2),(6,3),(7,7),(8,6)} else
  if i = 3 then {(2,3),(3,2),(4,0),(5,4),(6,5),(7,6),(8,7)} else
  ∅
theorem ok1 : OK roots [(5, 34)] c1 w1 := Fast.ok_fast (by decide +kernel)
theorem solved : Universal roots := by
  apply universal (gs := groups) (by decide +kernel)
  intro B h
  rw [show paths groups = [[(5, 10)], [(5, 34)]] by decide +kernel] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact ⟨_,_,ok0⟩
  · exact ⟨_,_,ok1⟩
end EFL13M33Three.QuadNine.Fork7.PoolY0907

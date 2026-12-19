module
public import EFL13.M33Three.QuadNineCheck7
public import EFL13.M33Three.QuadNinePoolFast
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork7.PoolY0910
open LL Finset
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
def roots : Rep := [84, 104, 131, 152, 164, 262, 265, 304, 448]
def groups : List Fork := [(5, 10, 18)]
def c0 (a : ℕ) : Shade :=
  if a == 84 then 4 else
  if a == 104 then 8 else
  if a == 131 then 8 else
  if a == 152 then 5 else
  if a == 164 then 3 else
  if a == 262 then 2 else
  if a == 265 then 7 else
  if a == 304 then 1 else
  if a == 448 then 0 else
  if a == 5 then 0 else
  if a == 10 then 0 else
  if a == 12 then 1 else
  if a == 17 then 2 else
  if a == 18 then 3 else
  if a == 33 then 4 else
  if a == 34 then 5 else
  if a == 65 then 6 else
  if a == 66 then 7 else
  0
def w0 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,1),(1,6),(4,0),(5,7),(6,2),(7,4),(8,5)} else
  if i = 1 then {(1,1),(2,7),(3,3),(4,6),(6,5),(7,2),(8,4)} else
  if i = 2 then {(0,3),(2,5),(3,4),(5,2),(6,1),(7,7),(8,6)} else
  if i = 3 then {(0,5),(1,4),(3,2),(4,7),(5,0),(6,3),(7,6)} else
  ∅
theorem ok0 : OK roots [(5, 10)] c0 w0 := Fast.ok_fast (by decide +kernel)
def c1 (a : ℕ) : Shade :=
  if a == 84 then 5 else
  if a == 104 then 0 else
  if a == 131 then 2 else
  if a == 152 then 7 else
  if a == 164 then 8 else
  if a == 262 then 4 else
  if a == 265 then 8 else
  if a == 304 then 1 else
  if a == 448 then 3 else
  if a == 5 then 0 else
  if a == 10 then 1 else
  if a == 12 then 2 else
  if a == 17 then 3 else
  if a == 18 then 0 else
  if a == 33 then 4 else
  if a == 34 then 5 else
  if a == 65 then 6 else
  if a == 66 then 7 else
  0
def w1 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,5),(1,6),(2,1),(3,3),(4,2),(5,7),(7,4)} else
  if i = 1 then {(0,7),(2,3),(3,6),(5,2),(6,4),(7,1),(8,5)} else
  if i = 2 then {(0,1),(2,7),(3,4),(5,3),(6,2),(7,5),(8,6)} else
  if i = 3 then {(1,3),(2,6),(3,5),(4,4),(6,1),(7,0),(8,7)} else
  ∅
theorem ok1 : OK roots [(5, 18)] c1 w1 := Fast.ok_fast (by decide +kernel)
theorem solved : Universal roots := by
  apply universal (gs := groups) (by decide +kernel)
  intro B h
  rw [show paths groups = [[(5, 10)], [(5, 18)]] by decide +kernel] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact ⟨_,_,ok0⟩
  · exact ⟨_,_,ok1⟩
end EFL13M33Three.QuadNine.Fork7.PoolY0910

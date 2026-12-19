module
public import EFL13.M33Three.QuadNineCheck7
public import EFL13.M33Three.QuadNinePoolFast
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork7.PoolY0909
open LL Finset
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
def roots : Rep := [52, 76, 137, 162, 208, 266, 273, 352, 388]
def groups : List Fork := [(3, 24, 40)]
def c0 (a : ℕ) : Shade :=
  if a == 52 then 6 else
  if a == 76 then 8 else
  if a == 137 then 2 else
  if a == 162 then 8 else
  if a == 208 then 4 else
  if a == 266 then 1 else
  if a == 273 then 8 else
  if a == 352 then 2 else
  if a == 388 then 3 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 18 then 3 else
  if a == 24 then 0 else
  if a == 33 then 4 else
  if a == 40 then 5 else
  if a == 65 then 6 else
  if a == 66 then 7 else
  0
def w0 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,7),(3,6),(4,2),(5,3),(6,0),(7,5),(8,4)} else
  if i = 1 then {(0,7),(1,6),(2,4),(3,3),(6,1),(7,0),(8,5)} else
  if i = 2 then {(1,4),(2,5),(4,1),(5,0),(6,3),(7,7),(8,6)} else
  if i = 3 then {(0,3),(1,5),(2,0),(3,4),(5,1),(7,6),(8,7)} else
  ∅
theorem ok0 : OK roots [(3, 24)] c0 w0 := Fast.ok_fast (by decide +kernel)
def c1 (a : ℕ) : Shade :=
  if a == 52 then 6 else
  if a == 76 then 8 else
  if a == 137 then 7 else
  if a == 162 then 8 else
  if a == 208 then 0 else
  if a == 266 then 1 else
  if a == 273 then 8 else
  if a == 352 then 2 else
  if a == 388 then 3 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 18 then 3 else
  if a == 24 then 4 else
  if a == 33 then 5 else
  if a == 40 then 0 else
  if a == 65 then 6 else
  if a == 66 then 7 else
  0
def w1 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,6),(2,7),(4,2),(5,3),(6,1),(7,5),(8,4)} else
  if i = 1 then {(0,2),(2,0),(3,6),(4,7),(6,3),(7,4),(8,5)} else
  if i = 2 then {(1,5),(3,3),(4,1),(5,7),(6,4),(7,2),(8,0)} else
  if i = 3 then {(0,3),(1,4),(3,2),(5,1),(6,5),(7,6),(8,7)} else
  ∅
theorem ok1 : OK roots [(3, 40)] c1 w1 := Fast.ok_fast (by decide +kernel)
theorem solved : Universal roots := by
  apply universal (gs := groups) (by decide +kernel)
  intro B h
  rw [show paths groups = [[(3, 24)], [(3, 40)]] by decide +kernel] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact ⟨_,_,ok0⟩
  · exact ⟨_,_,ok1⟩
end EFL13M33Three.QuadNine.Fork7.PoolY0909

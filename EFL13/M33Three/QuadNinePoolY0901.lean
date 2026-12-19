module
public import EFL13.M33Three.QuadNineCheck7
public import EFL13.M33Three.QuadNinePoolFast
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork7.PoolY0901
open LL Finset
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
def roots : Rep := [7, 88, 100, 146, 168, 265, 304, 322, 388]
def groups : List Fork := [(10, 17, 20)]
def c0 (a : ℕ) : Shade :=
  if a == 7 then 7 else
  if a == 88 then 4 else
  if a == 100 then 8 else
  if a == 146 then 8 else
  if a == 168 then 5 else
  if a == 265 then 8 else
  if a == 304 then 1 else
  if a == 322 then 3 else
  if a == 388 then 0 else
  if a == 10 then 0 else
  if a == 12 then 1 else
  if a == 17 then 0 else
  if a == 20 then 2 else
  if a == 33 then 3 else
  if a == 34 then 4 else
  if a == 65 then 5 else
  if a == 129 then 6 else
  if a == 192 then 7 else
  0
def w0 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,1),(1,2),(2,6),(3,3),(4,5),(5,7),(8,4)} else
  if i = 1 then {(0,2),(2,3),(3,7),(5,6),(6,0),(7,4),(8,5)} else
  if i = 2 then {(1,5),(2,4),(4,7),(5,2),(6,1),(7,3),(8,6)} else
  if i = 3 then {(0,4),(1,1),(2,5),(3,2),(4,3),(6,6),(8,7)} else
  ∅
theorem ok0 : OK roots [(10, 17)] c0 w0 := Fast.ok_fast (by decide +kernel)
def c1 (a : ℕ) : Shade :=
  if a == 7 then 7 else
  if a == 88 then 4 else
  if a == 100 then 8 else
  if a == 146 then 8 else
  if a == 168 then 5 else
  if a == 265 then 8 else
  if a == 304 then 1 else
  if a == 322 then 3 else
  if a == 388 then 2 else
  if a == 10 then 0 else
  if a == 12 then 1 else
  if a == 17 then 2 else
  if a == 20 then 0 else
  if a == 33 then 3 else
  if a == 34 then 4 else
  if a == 65 then 5 else
  if a == 129 then 6 else
  if a == 192 then 7 else
  0
def w1 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,0),(1,2),(2,5),(3,3),(4,7),(5,6),(8,4)} else
  if i = 1 then {(0,1),(2,3),(3,2),(4,6),(5,7),(6,0),(8,5)} else
  if i = 2 then {(1,5),(2,4),(3,7),(4,3),(5,2),(6,1),(8,6)} else
  if i = 3 then {(0,4),(1,1),(2,6),(4,5),(5,0),(6,2),(8,7)} else
  ∅
theorem ok1 : OK roots [(10, 20)] c1 w1 := Fast.ok_fast (by decide +kernel)
theorem solved : Universal roots := by
  apply universal (gs := groups) (by decide +kernel)
  intro B h
  rw [show paths groups = [[(10, 17)], [(10, 20)]] by decide +kernel] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact ⟨_,_,ok0⟩
  · exact ⟨_,_,ok1⟩
end EFL13M33Three.QuadNine.Fork7.PoolY0901

module
public import EFL13.M33Three.QuadNineCheck7
public import EFL13.M33Three.QuadNinePoolFast
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork7.PoolY0904
open LL Finset
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
def roots : Rep := [25, 82, 100, 140, 162, 193, 266, 276, 289]
def groups : List Fork := [(3, 40, 48)]
def c0 (a : ℕ) : Shade :=
  if a == 25 then 7 else
  if a == 82 then 8 else
  if a == 100 then 5 else
  if a == 140 then 8 else
  if a == 162 then 1 else
  if a == 193 then 2 else
  if a == 266 then 3 else
  if a == 276 then 4 else
  if a == 289 then 8 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 40 then 0 else
  if a == 48 then 3 else
  if a == 72 then 4 else
  if a == 144 then 5 else
  if a == 320 then 6 else
  if a == 384 then 7 else
  0
def w0 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,6),(2,7),(3,5),(4,0),(5,4),(6,3),(8,1)} else
  if i = 1 then {(0,3),(1,4),(3,2),(4,6),(5,7),(6,1),(7,0)} else
  if i = 2 then {(0,4),(1,6),(2,0),(4,1),(5,2),(6,7),(7,3)} else
  if i = 3 then {(0,5),(1,7),(2,3),(3,1),(4,2),(5,6),(6,0)} else
  ∅
theorem ok0 : OK roots [(3, 40)] c0 w0 := Fast.ok_fast (by decide +kernel)
def c1 (a : ℕ) : Shade :=
  if a == 25 then 7 else
  if a == 82 then 1 else
  if a == 100 then 5 else
  if a == 140 then 6 else
  if a == 162 then 4 else
  if a == 193 then 8 else
  if a == 266 then 5 else
  if a == 276 then 8 else
  if a == 289 then 2 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 40 then 3 else
  if a == 48 then 0 else
  if a == 72 then 4 else
  if a == 144 then 5 else
  if a == 320 then 6 else
  if a == 384 then 7 else
  0
def w1 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,6),(1,7),(2,4),(3,1),(6,2),(7,0),(8,3)} else
  if i = 1 then {(0,4),(2,0),(3,2),(4,6),(5,7),(6,3),(7,1)} else
  if i = 2 then {(0,3),(1,6),(3,0),(4,4),(5,1),(6,7),(7,2)} else
  if i = 3 then {(0,5),(2,7),(4,2),(5,6),(6,0),(7,3),(8,4)} else
  ∅
theorem ok1 : OK roots [(3, 48)] c1 w1 := Fast.ok_fast (by decide +kernel)
theorem solved : Universal roots := by
  apply universal (gs := groups) (by decide +kernel)
  intro B h
  rw [show paths groups = [[(3, 40)], [(3, 48)]] by decide +kernel] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact ⟨_,_,ok0⟩
  · exact ⟨_,_,ok1⟩
end EFL13M33Three.QuadNine.Fork7.PoolY0904

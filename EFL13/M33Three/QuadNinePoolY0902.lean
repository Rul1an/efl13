module
public import EFL13.M33Three.QuadNineCheck7
public import EFL13.M33Three.QuadNinePoolFast
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork7.PoolY0902
open LL Finset
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
def roots : Rep := [14, 25, 82, 104, 148, 161, 292, 321, 386]
def groups : List Fork := [(3, 48, 272)]
def c0 (a : ℕ) : Shade :=
  if a == 14 then 7 else
  if a == 25 then 3 else
  if a == 82 then 4 else
  if a == 104 then 1 else
  if a == 148 then 8 else
  if a == 161 then 6 else
  if a == 292 then 5 else
  if a == 321 then 8 else
  if a == 386 then 1 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 34 then 2 else
  if a == 48 then 0 else
  if a == 68 then 3 else
  if a == 136 then 4 else
  if a == 192 then 5 else
  if a == 264 then 6 else
  if a == 272 then 7 else
  0
def w0 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,4),(1,5),(3,0),(5,7),(6,6),(7,3),(8,2)} else
  if i = 1 then {(1,6),(2,0),(3,5),(5,4),(6,7),(7,2),(8,3)} else
  if i = 2 then {(0,5),(1,3),(2,4),(3,2),(4,6),(6,0),(7,7)} else
  if i = 3 then {(0,7),(2,6),(4,1),(5,3),(6,2),(7,0),(8,4)} else
  ∅
theorem ok0 : OK roots [(3, 48)] c0 w0 := Fast.ok_fast (by decide +kernel)
def c1 (a : ℕ) : Shade :=
  if a == 14 then 6 else
  if a == 25 then 8 else
  if a == 82 then 5 else
  if a == 104 then 0 else
  if a == 148 then 7 else
  if a == 161 then 4 else
  if a == 292 then 8 else
  if a == 321 then 2 else
  if a == 386 then 1 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 34 then 2 else
  if a == 48 then 3 else
  if a == 68 then 4 else
  if a == 136 then 5 else
  if a == 192 then 6 else
  if a == 264 then 7 else
  if a == 272 then 0 else
  0
def w1 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,4),(2,0),(3,1),(4,6),(5,5),(6,7),(8,3)} else
  if i = 1 then {(0,7),(1,3),(2,5),(3,2),(5,6),(6,1),(8,4)} else
  if i = 2 then {(0,6),(1,7),(2,3),(4,4),(5,1),(7,0),(8,5)} else
  if i = 3 then {(0,5),(2,2),(3,4),(4,1),(5,7),(6,3),(8,6)} else
  ∅
theorem ok1 : OK roots [(3, 272)] c1 w1 := Fast.ok_fast (by decide +kernel)
theorem solved : Universal roots := by
  apply universal (gs := groups) (by decide +kernel)
  intro B h
  rw [show paths groups = [[(3, 48)], [(3, 272)]] by decide +kernel] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact ⟨_,_,ok0⟩
  · exact ⟨_,_,ok1⟩
end EFL13M33Three.QuadNine.Fork7.PoolY0902

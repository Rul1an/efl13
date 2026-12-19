module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X25
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c55 (a : ℕ) : Shade :=
  if a == 100 then 0 else
  if a == 168 then 1 else
  if a == 208 then 2 else
  if a == 304 then 8 else
  if a == 328 then 7 else
  if a == 388 then 5 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 2 else
  if a == 10 then 3 else
  if a == 12 then 4 else
  if a == 17 then 5 else
  if a == 18 then 6 else
  if a == 20 then 3 else
  if a == 24 then 0 else
  if a == 33 then 7 else
  if a == 34 then 4 else
  if a == 65 then 4 else
  if a == 66 then 5 else
  if a == 129 then 3 else
  if a == 130 then 7 else
  if a == 257 then 6 else
  if a == 258 then 1 else
  0
def w55 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,6),(3,5),(5,3),(6,1),(8,2)} else
  if i = 1 then {(2,7),(4,4),(5,2),(7,6),(8,0)} else
  if i = 2 then {(4,1),(5,6),(6,3),(7,0),(8,4)} else
  if i = 3 then {(4,7),(5,5),(6,6),(7,4),(8,3)} else
  ∅
theorem ok55 : OK [100, 168, 208, 304, 328, 388] [(3, 24), (5, 258), (6, 9), (10, 20), (10, 129), (12, 34), (12, 65), (17, 66), (18, 257), (20, 129), (33, 130), (34, 65)] c55 w55 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c56 (a : ℕ) : Shade :=
  if a == 100 then 8 else
  if a == 168 then 2 else
  if a == 208 then 3 else
  if a == 304 then 1 else
  if a == 328 then 0 else
  if a == 388 then 4 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 4 else
  if a == 18 then 5 else
  if a == 20 then 6 else
  if a == 24 then 7 else
  if a == 33 then 7 else
  if a == 34 then 6 else
  if a == 65 then 5 else
  if a == 66 then 1 else
  if a == 129 then 6 else
  if a == 130 then 7 else
  if a == 257 then 2 else
  if a == 258 then 3 else
  0
def w56 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,6),(5,5),(6,2),(7,0),(8,7)} else
  if i = 1 then {(2,0),(4,2),(5,3),(7,1),(8,5)} else
  if i = 2 then {(2,7),(3,1),(5,0),(6,4),(8,6)} else
  if i = 3 then {(2,3),(4,0),(5,4),(6,7),(7,5)} else
  ∅
theorem ok56 : OK [100, 168, 208, 304, 328, 388] [(5, 66), (6, 257), (9, 258), (10, 17), (12, 18), (12, 65), (18, 65), (20, 34), (20, 129), (24, 33), (24, 130), (33, 130), (34, 129)] c56 w56 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X25

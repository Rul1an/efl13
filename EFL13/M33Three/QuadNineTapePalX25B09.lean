module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X25
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c45 (a : ℕ) : Shade :=
  if a == 100 then 3 else
  if a == 168 then 2 else
  if a == 208 then 7 else
  if a == 304 then 1 else
  if a == 328 then 8 else
  if a == 388 then 0 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 2 else
  if a == 18 then 5 else
  if a == 20 then 4 else
  if a == 24 then 6 else
  if a == 33 then 4 else
  if a == 34 then 7 else
  if a == 65 then 5 else
  if a == 66 then 1 else
  if a == 129 then 6 else
  if a == 130 then 3 else
  if a == 257 then 7 else
  if a == 258 then 6 else
  0
def w45 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,0),(5,6),(6,4),(7,5),(8,3)} else
  if i = 1 then {(3,0),(4,3),(5,5),(6,2),(8,4)} else
  if i = 2 then {(2,6),(3,7),(6,0),(7,1),(8,2)} else
  if i = 3 then {(2,7),(5,0),(6,6),(7,4),(8,5)} else
  ∅
theorem ok45 : OK [100, 168, 208, 304, 328, 388] [(5, 66), (6, 17), (9, 130), (10, 20), (10, 33), (12, 18), (12, 65), (18, 65), (20, 33), (24, 129), (24, 258), (34, 257), (129, 258)] c45 w45 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c46 (a : ℕ) : Shade :=
  if a == 100 then 8 else
  if a == 168 then 6 else
  if a == 208 then 3 else
  if a == 304 then 2 else
  if a == 328 then 0 else
  if a == 388 then 4 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 6 else
  if a == 18 then 5 else
  if a == 20 then 0 else
  if a == 24 then 1 else
  if a == 33 then 4 else
  if a == 34 then 7 else
  if a == 65 then 5 else
  if a == 66 then 6 else
  if a == 129 then 2 else
  if a == 130 then 1 else
  if a == 257 then 7 else
  if a == 258 then 3 else
  0
def w46 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,2),(5,3),(6,7),(7,5),(8,6)} else
  if i = 1 then {(4,4),(5,0),(6,1),(7,7),(8,5)} else
  if i = 2 then {(2,6),(3,7),(5,1),(6,4),(7,0)} else
  if i = 3 then {(2,3),(4,7),(5,5),(6,2),(8,1)} else
  ∅
theorem ok46 : OK [100, 168, 208, 304, 328, 388] [(3, 20), (5, 24), (5, 130), (6, 129), (9, 258), (10, 33), (12, 18), (12, 65), (17, 66), (18, 65), (24, 130), (34, 257)] c46 w46 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c47 (a : ℕ) : Shade :=
  if a == 100 then 8 else
  if a == 168 then 6 else
  if a == 208 then 2 else
  if a == 304 then 1 else
  if a == 328 then 0 else
  if a == 388 then 3 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 6 else
  if a == 18 then 3 else
  if a == 20 then 0 else
  if a == 24 then 7 else
  if a == 33 then 7 else
  if a == 34 then 5 else
  if a == 65 then 5 else
  if a == 66 then 7 else
  if a == 129 then 4 else
  if a == 130 then 1 else
  if a == 257 then 2 else
  if a == 258 then 6 else
  0
def w47 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,6),(3,1),(5,0),(6,4),(7,7)} else
  if i = 1 then {(2,4),(5,3),(6,1),(7,0),(8,5)} else
  if i = 2 then {(3,2),(5,4),(6,3),(7,5),(8,7)} else
  if i = 3 then {(2,7),(4,5),(5,2),(6,6),(8,4)} else
  ∅
theorem ok47 : OK [100, 168, 208, 304, 328, 388] [(3, 20), (5, 130), (6, 257), (9, 18), (10, 129), (12, 34), (12, 65), (17, 258), (24, 33), (24, 66), (33, 66), (34, 65)] c47 w47 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c48 (a : ℕ) : Shade :=
  if a == 100 then 4 else
  if a == 168 then 0 else
  if a == 208 then 1 else
  if a == 304 then 8 else
  if a == 328 then 7 else
  if a == 388 then 3 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 6 else
  if a == 18 then 5 else
  if a == 20 then 0 else
  if a == 24 then 2 else
  if a == 33 then 2 else
  if a == 34 then 7 else
  if a == 65 then 5 else
  if a == 66 then 3 else
  if a == 129 then 7 else
  if a == 130 then 6 else
  if a == 257 then 4 else
  if a == 258 then 1 else
  0
def w48 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,3),(5,5),(6,0),(7,2),(8,6)} else
  if i = 1 then {(2,6),(3,1),(5,3),(6,2),(8,0)} else
  if i = 2 then {(3,6),(4,7),(5,1),(7,4),(8,5)} else
  if i = 3 then {(2,7),(4,4),(6,6),(7,5),(8,2)} else
  ∅
theorem ok48 : OK [100, 168, 208, 304, 328, 388] [(3, 20), (5, 258), (6, 24), (6, 33), (9, 66), (10, 257), (12, 18), (12, 65), (17, 130), (18, 65), (24, 33), (34, 129)] c48 w48 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c49 (a : ℕ) : Shade :=
  if a == 100 then 6 else
  if a == 168 then 0 else
  if a == 208 then 8 else
  if a == 304 then 4 else
  if a == 328 then 2 else
  if a == 388 then 3 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 6 else
  if a == 18 then 5 else
  if a == 20 then 0 else
  if a == 24 then 1 else
  if a == 33 then 2 else
  if a == 34 then 3 else
  if a == 65 then 4 else
  if a == 66 then 7 else
  if a == 129 then 5 else
  if a == 130 then 6 else
  if a == 257 then 7 else
  if a == 258 then 1 else
  0
def w49 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,3),(5,7),(6,1),(7,2),(8,0)} else
  if i = 1 then {(3,6),(5,1),(6,0),(7,7),(8,5)} else
  if i = 2 then {(2,7),(4,2),(5,5),(6,3),(7,4)} else
  if i = 3 then {(2,4),(4,7),(6,5),(7,1),(8,6)} else
  ∅
theorem ok49 : OK [100, 168, 208, 304, 328, 388] [(3, 20), (5, 24), (5, 258), (6, 33), (9, 34), (10, 65), (12, 18), (12, 129), (17, 130), (18, 129), (24, 258), (66, 257)] c49 w49 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X25

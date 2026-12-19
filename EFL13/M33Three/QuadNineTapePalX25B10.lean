module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X25
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c50 (a : ℕ) : Shade :=
  if a == 100 then 3 else
  if a == 168 then 6 else
  if a == 208 then 8 else
  if a == 304 then 1 else
  if a == 328 then 2 else
  if a == 388 then 0 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 5 else
  if a == 18 then 6 else
  if a == 20 then 4 else
  if a == 24 then 0 else
  if a == 33 then 2 else
  if a == 34 then 7 else
  if a == 65 then 6 else
  if a == 66 then 1 else
  if a == 129 then 7 else
  if a == 130 then 5 else
  if a == 257 then 4 else
  if a == 258 then 3 else
  0
def w50 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,1),(4,2),(6,5),(7,4),(8,7)} else
  if i = 1 then {(4,3),(5,0),(6,7),(7,1),(8,5)} else
  if i = 2 then {(2,7),(5,5),(6,4),(7,3),(8,6)} else
  if i = 3 then {(2,6),(3,7),(5,4),(6,0),(7,2)} else
  ∅
theorem ok50 : OK [100, 168, 208, 304, 328, 388] [(3, 24), (5, 66), (6, 33), (9, 258), (10, 20), (10, 257), (12, 17), (12, 130), (17, 130), (18, 65), (20, 257), (34, 129)] c50 w50 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c51 (a : ℕ) : Shade :=
  if a == 100 then 0 else
  if a == 168 then 6 else
  if a == 208 then 1 else
  if a == 304 then 2 else
  if a == 328 then 5 else
  if a == 388 then 8 else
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
  if a == 33 then 3 else
  if a == 34 then 5 else
  if a == 65 then 6 else
  if a == 66 then 4 else
  if a == 129 then 4 else
  if a == 130 then 7 else
  if a == 257 then 7 else
  if a == 258 then 1 else
  0
def w51 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,1),(4,7),(6,3),(7,2),(8,4)} else
  if i = 1 then {(2,7),(5,4),(6,2),(7,3),(8,0)} else
  if i = 2 then {(2,5),(4,4),(5,7),(7,0),(8,6)} else
  if i = 3 then {(2,6),(5,1),(6,7),(7,5),(8,3)} else
  ∅
theorem ok51 : OK [100, 168, 208, 304, 328, 388] [(3, 24), (5, 258), (6, 9), (10, 20), (10, 33), (12, 66), (12, 129), (17, 34), (18, 65), (20, 33), (66, 129), (130, 257)] c51 w51 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c52 (a : ℕ) : Shade :=
  if a == 100 then 8 else
  if a == 168 then 2 else
  if a == 208 then 1 else
  if a == 304 then 4 else
  if a == 328 then 6 else
  if a == 388 then 0 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 6 else
  if a == 18 then 5 else
  if a == 20 then 7 else
  if a == 24 then 0 else
  if a == 33 then 5 else
  if a == 34 then 7 else
  if a == 65 then 2 else
  if a == 66 then 3 else
  if a == 129 then 4 else
  if a == 130 then 6 else
  if a == 257 then 7 else
  if a == 258 then 1 else
  0
def w52 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,4),(5,1),(6,0),(7,7),(8,3)} else
  if i = 1 then {(2,6),(5,0),(6,4),(7,3),(8,5)} else
  if i = 2 then {(3,1),(4,2),(5,3),(6,7),(7,5)} else
  if i = 3 then {(3,7),(4,3),(5,6),(6,5),(8,2)} else
  ∅
theorem ok52 : OK [100, 168, 208, 304, 328, 388] [(3, 24), (5, 258), (6, 65), (9, 66), (10, 129), (12, 18), (12, 33), (17, 130), (18, 33), (20, 34), (20, 257), (34, 257)] c52 w52 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c53 (a : ℕ) : Shade :=
  if a == 100 then 7 else
  if a == 168 then 6 else
  if a == 208 then 8 else
  if a == 304 then 2 else
  if a == 328 then 1 else
  if a == 388 then 0 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 6 else
  if a == 18 then 1 else
  if a == 20 then 3 else
  if a == 24 then 7 else
  if a == 33 then 4 else
  if a == 34 then 5 else
  if a == 65 then 2 else
  if a == 66 then 6 else
  if a == 129 then 5 else
  if a == 130 then 7 else
  if a == 257 then 7 else
  if a == 258 then 3 else
  0
def w53 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,0),(4,5),(6,4),(7,1),(8,6)} else
  if i = 1 then {(4,4),(5,1),(6,0),(7,3),(8,5)} else
  if i = 2 then {(4,0),(5,3),(6,5),(7,2),(8,4)} else
  if i = 3 then {(2,6),(3,2),(5,0),(6,3),(7,4)} else
  ∅
theorem ok53 : OK [100, 168, 208, 304, 328, 388] [(5, 18), (6, 65), (9, 20), (9, 258), (10, 33), (12, 34), (12, 129), (17, 66), (20, 258), (24, 130), (24, 257), (34, 129), (130, 257)] c53 w53 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c54 (a : ℕ) : Shade :=
  if a == 100 then 3 else
  if a == 168 then 1 else
  if a == 208 then 4 else
  if a == 304 then 8 else
  if a == 328 then 2 else
  if a == 388 then 0 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 6 else
  if a == 18 then 5 else
  if a == 20 then 7 else
  if a == 24 then 0 else
  if a == 33 then 4 else
  if a == 34 then 7 else
  if a == 65 then 5 else
  if a == 66 then 1 else
  if a == 129 then 2 else
  if a == 130 then 3 else
  if a == 257 then 7 else
  if a == 258 then 6 else
  0
def w54 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,4),(4,1),(5,2),(6,6),(8,5)} else
  if i = 1 then {(4,2),(5,0),(6,7),(7,6),(8,3)} else
  if i = 2 then {(3,6),(4,3),(5,5),(7,7),(8,4)} else
  if i = 3 then {(3,7),(5,6),(6,0),(7,5),(8,1)} else
  ∅
theorem ok54 : OK [100, 168, 208, 304, 328, 388] [(3, 24), (5, 66), (6, 129), (9, 130), (10, 33), (12, 18), (12, 65), (17, 258), (18, 65), (20, 34), (20, 257), (34, 257)] c54 w54 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X25

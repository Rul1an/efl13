module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X25
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c20 (a : ℕ) : Shade :=
  if a == 100 then 0 else
  if a == 168 then 1 else
  if a == 208 then 4 else
  if a == 304 then 2 else
  if a == 328 then 6 else
  if a == 388 then 8 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 6 else
  if a == 18 then 3 else
  if a == 20 then 7 else
  if a == 24 then 0 else
  if a == 33 then 4 else
  if a == 34 then 7 else
  if a == 65 then 2 else
  if a == 66 then 5 else
  if a == 129 then 5 else
  if a == 130 then 6 else
  if a == 257 then 7 else
  if a == 258 then 1 else
  0
def w20 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,3),(3,2),(5,6),(7,7),(8,0)} else
  if i = 1 then {(2,4),(5,5),(6,7),(7,0),(8,3)} else
  if i = 2 then {(3,7),(4,1),(6,3),(7,2),(8,5)} else
  if i = 3 then {(2,6),(4,5),(5,3),(6,1),(8,4)} else
  ∅
theorem ok20 : OK [100, 168, 208, 304, 328, 388] [(3, 24), (5, 258), (6, 65), (9, 18), (10, 33), (12, 66), (12, 129), (17, 130), (20, 34), (20, 257), (34, 257), (66, 129)] c20 w20 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c21 (a : ℕ) : Shade :=
  if a == 100 then 5 else
  if a == 168 then 8 else
  if a == 208 then 1 else
  if a == 304 then 2 else
  if a == 328 then 6 else
  if a == 388 then 0 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 1 else
  if a == 12 then 4 else
  if a == 17 then 4 else
  if a == 18 then 5 else
  if a == 20 then 3 else
  if a == 24 then 0 else
  if a == 33 then 6 else
  if a == 34 then 4 else
  if a == 65 then 2 else
  if a == 66 then 7 else
  if a == 129 then 5 else
  if a == 130 then 6 else
  if a == 257 then 7 else
  if a == 258 then 3 else
  0
def w21 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,7),(5,0),(6,4),(7,3),(8,5)} else
  if i = 1 then {(3,5),(4,6),(5,7),(6,3),(7,4)} else
  if i = 2 then {(4,7),(5,1),(6,0),(7,2),(8,4)} else
  if i = 3 then {(2,6),(3,2),(5,3),(7,7),(8,1)} else
  ∅
theorem ok21 : OK [100, 168, 208, 304, 328, 388] [(3, 24), (5, 10), (6, 65), (9, 20), (9, 258), (12, 17), (12, 34), (17, 34), (18, 129), (20, 258), (33, 130), (66, 257)] c21 w21 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c22 (a : ℕ) : Shade :=
  if a == 100 then 0 else
  if a == 168 then 6 else
  if a == 208 then 1 else
  if a == 304 then 2 else
  if a == 328 then 8 else
  if a == 388 then 7 else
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
  if a == 33 then 4 else
  if a == 34 then 7 else
  if a == 65 then 7 else
  if a == 66 then 4 else
  if a == 129 then 3 else
  if a == 130 then 5 else
  if a == 257 then 6 else
  if a == 258 then 1 else
  0
def w22 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,5),(3,1),(5,3),(6,2),(7,0)} else
  if i = 1 then {(3,5),(5,1),(6,3),(7,4),(8,0)} else
  if i = 2 then {(2,6),(4,7),(6,5),(7,2),(8,4)} else
  if i = 3 then {(3,7),(4,4),(5,5),(6,6),(8,3)} else
  ∅
theorem ok22 : OK [100, 168, 208, 304, 328, 388] [(3, 24), (5, 258), (6, 9), (10, 20), (10, 129), (12, 33), (12, 66), (17, 130), (18, 257), (20, 129), (33, 66), (34, 65)] c22 w22 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c23 (a : ℕ) : Shade :=
  if a == 100 then 7 else
  if a == 168 then 6 else
  if a == 208 then 3 else
  if a == 304 then 8 else
  if a == 328 then 0 else
  if a == 388 then 4 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 4 else
  if a == 18 then 6 else
  if a == 20 then 0 else
  if a == 24 then 1 else
  if a == 33 then 5 else
  if a == 34 then 1 else
  if a == 65 then 6 else
  if a == 66 then 5 else
  if a == 129 then 2 else
  if a == 130 then 7 else
  if a == 257 then 7 else
  if a == 258 then 3 else
  0
def w23 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,7),(4,5),(5,4),(6,2),(8,6)} else
  if i = 1 then {(4,2),(5,0),(6,4),(7,5),(8,1)} else
  if i = 2 then {(2,3),(4,7),(5,2),(7,1),(8,5)} else
  if i = 3 then {(2,6),(3,2),(5,3),(6,1),(7,0)} else
  ∅
theorem ok23 : OK [100, 168, 208, 304, 328, 388] [(3, 20), (5, 24), (5, 34), (6, 129), (9, 258), (10, 17), (12, 33), (12, 66), (18, 65), (24, 34), (33, 66), (130, 257)] c23 w23 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c24 (a : ℕ) : Shade :=
  if a == 100 then 5 else
  if a == 168 then 8 else
  if a == 208 then 3 else
  if a == 304 then 0 else
  if a == 328 then 2 else
  if a == 388 then 4 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 0 else
  if a == 17 then 2 else
  if a == 18 then 5 else
  if a == 20 then 6 else
  if a == 24 then 7 else
  if a == 33 then 7 else
  if a == 34 then 6 else
  if a == 65 then 4 else
  if a == 66 then 1 else
  if a == 129 then 5 else
  if a == 130 then 7 else
  if a == 257 then 6 else
  if a == 258 then 3 else
  0
def w24 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,7),(3,1),(5,4),(7,6),(8,5)} else
  if i = 1 then {(3,6),(5,3),(6,0),(7,1),(8,7)} else
  if i = 2 then {(2,3),(4,4),(5,1),(6,7),(7,2)} else
  if i = 3 then {(3,5),(5,2),(6,6),(7,0),(8,1)} else
  ∅
theorem ok24 : OK [100, 168, 208, 304, 328, 388] [(3, 12), (5, 66), (6, 17), (9, 258), (10, 65), (18, 129), (20, 34), (20, 257), (24, 33), (24, 130), (33, 130), (34, 257)] c24 w24 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X25

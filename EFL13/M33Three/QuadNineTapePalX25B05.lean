module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X25
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c25 (a : ℕ) : Shade :=
  if a == 100 then 5 else
  if a == 168 then 2 else
  if a == 208 then 8 else
  if a == 304 then 0 else
  if a == 328 then 1 else
  if a == 388 then 4 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 0 else
  if a == 17 then 5 else
  if a == 18 then 3 else
  if a == 20 then 6 else
  if a == 24 then 7 else
  if a == 33 then 7 else
  if a == 34 then 6 else
  if a == 65 then 4 else
  if a == 66 then 7 else
  if a == 129 then 6 else
  if a == 130 then 1 else
  if a == 257 then 2 else
  if a == 258 then 5 else
  0
def w25 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,4),(5,3),(6,2),(7,7),(8,6)} else
  if i = 1 then {(3,6),(4,1),(6,0),(7,5),(8,3)} else
  if i = 2 then {(2,3),(4,2),(5,1),(7,0),(8,7)} else
  if i = 3 then {(2,7),(3,5),(5,4),(6,6),(7,3)} else
  ∅
theorem ok25 : OK [100, 168, 208, 304, 328, 388] [(3, 12), (5, 130), (6, 257), (9, 18), (10, 65), (17, 258), (20, 34), (20, 129), (24, 33), (24, 66), (33, 66), (34, 129)] c25 w25 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c26 (a : ℕ) : Shade :=
  if a == 100 then 8 else
  if a == 168 then 5 else
  if a == 208 then 0 else
  if a == 304 then 2 else
  if a == 328 then 1 else
  if a == 388 then 3 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 2 else
  if a == 10 then 3 else
  if a == 12 then 4 else
  if a == 17 then 5 else
  if a == 18 then 4 else
  if a == 20 then 6 else
  if a == 24 then 7 else
  if a == 33 then 3 else
  if a == 34 then 1 else
  if a == 65 then 6 else
  if a == 66 then 5 else
  if a == 129 then 7 else
  if a == 130 then 6 else
  if a == 257 then 4 else
  if a == 258 then 7 else
  0
def w26 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,0),(4,3),(5,6),(6,4),(8,5)} else
  if i = 1 then {(2,0),(5,4),(6,3),(7,2),(8,6)} else
  if i = 2 then {(4,1),(5,7),(6,2),(7,4),(8,0)} else
  if i = 3 then {(2,5),(3,6),(5,0),(6,7),(7,1)} else
  ∅
theorem ok26 : OK [100, 168, 208, 304, 328, 388] [(5, 34), (6, 9), (10, 33), (12, 18), (12, 257), (17, 66), (18, 257), (20, 65), (20, 130), (24, 129), (24, 258), (65, 130), (129, 258)] c26 w26 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c27 (a : ℕ) : Shade :=
  if a == 100 then 4 else
  if a == 168 then 6 else
  if a == 208 then 8 else
  if a == 304 then 0 else
  if a == 328 then 1 else
  if a == 388 then 3 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 5 else
  if a == 18 then 3 else
  if a == 20 then 6 else
  if a == 24 then 2 else
  if a == 33 then 7 else
  if a == 34 then 1 else
  if a == 65 then 6 else
  if a == 66 then 5 else
  if a == 129 then 2 else
  if a == 130 then 7 else
  if a == 257 then 4 else
  if a == 258 then 6 else
  0
def w27 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,0),(3,7),(5,3),(6,2),(7,1)} else
  if i = 1 then {(3,0),(5,5),(6,7),(7,4),(8,2)} else
  if i = 2 then {(2,7),(4,4),(6,3),(7,0),(8,5)} else
  if i = 3 then {(4,1),(5,2),(6,0),(7,5),(8,7)} else
  ∅
theorem ok27 : OK [100, 168, 208, 304, 328, 388] [(5, 34), (6, 24), (6, 129), (9, 18), (10, 257), (12, 17), (12, 66), (17, 66), (20, 65), (20, 258), (24, 129), (33, 130), (65, 258)] c27 w27 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c28 (a : ℕ) : Shade :=
  if a == 100 then 4 else
  if a == 168 then 8 else
  if a == 208 then 3 else
  if a == 304 then 2 else
  if a == 328 then 1 else
  if a == 388 then 0 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 4 else
  if a == 18 then 1 else
  if a == 20 then 6 else
  if a == 24 then 0 else
  if a == 33 then 5 else
  if a == 34 then 3 else
  if a == 65 then 2 else
  if a == 66 then 7 else
  if a == 129 then 7 else
  if a == 130 then 6 else
  if a == 257 then 6 else
  if a == 258 then 5 else
  0
def w28 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,7),(5,0),(6,6),(7,5),(8,3)} else
  if i = 1 then {(2,3),(5,7),(6,5),(7,2),(8,4)} else
  if i = 2 then {(2,7),(3,2),(5,6),(6,0),(7,1)} else
  if i = 3 then {(3,6),(4,5),(5,1),(7,4),(8,7)} else
  ∅
theorem ok28 : OK [100, 168, 208, 304, 328, 388] [(3, 24), (5, 18), (6, 65), (9, 34), (10, 17), (12, 33), (12, 258), (20, 130), (20, 257), (33, 258), (66, 129), (130, 257)] c28 w28 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c29 (a : ℕ) : Shade :=
  if a == 100 then 0 else
  if a == 168 then 8 else
  if a == 208 then 2 else
  if a == 304 then 1 else
  if a == 328 then 7 else
  if a == 388 then 6 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 6 else
  if a == 18 then 7 else
  if a == 20 then 3 else
  if a == 24 then 0 else
  if a == 33 then 2 else
  if a == 34 then 6 else
  if a == 65 then 5 else
  if a == 66 then 3 else
  if a == 129 then 7 else
  if a == 130 then 1 else
  if a == 257 then 4 else
  if a == 258 then 5 else
  0
def w29 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,1),(4,4),(6,6),(7,5),(8,3)} else
  if i = 1 then {(2,7),(3,2),(5,3),(7,4),(8,0)} else
  if i = 2 then {(2,4),(5,5),(6,1),(7,0),(8,2)} else
  if i = 3 then {(3,6),(4,5),(5,7),(6,4),(7,3)} else
  ∅
theorem ok29 : OK [100, 168, 208, 304, 328, 388] [(3, 24), (5, 130), (6, 33), (9, 20), (9, 66), (10, 257), (12, 65), (12, 258), (17, 34), (18, 129), (20, 66), (65, 258)] c29 w29 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X25

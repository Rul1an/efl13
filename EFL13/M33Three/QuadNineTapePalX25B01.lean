module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X25
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c5 (a : ℕ) : Shade :=
  if a == 100 then 4 else
  if a == 168 then 2 else
  if a == 208 then 1 else
  if a == 304 then 3 else
  if a == 328 then 0 else
  if a == 388 then 8 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 4 else
  if a == 18 then 6 else
  if a == 20 then 0 else
  if a == 24 then 7 else
  if a == 33 then 5 else
  if a == 34 then 1 else
  if a == 65 then 2 else
  if a == 66 then 5 else
  if a == 129 then 7 else
  if a == 130 then 3 else
  if a == 257 then 6 else
  if a == 258 then 7 else
  0
def w5 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,1),(5,6),(6,7),(7,0),(8,5)} else
  if i = 1 then {(2,7),(4,5),(6,3),(7,6),(8,1)} else
  if i = 2 then {(2,6),(4,2),(5,7),(7,5),(8,4)} else
  if i = 3 then {(2,3),(3,6),(5,0),(7,4),(8,2)} else
  ∅
theorem ok5 : OK [100, 168, 208, 304, 328, 388] [(3, 20), (5, 34), (6, 65), (9, 130), (10, 17), (12, 33), (12, 66), (18, 257), (24, 129), (24, 258), (33, 66), (129, 258)] c5 w5 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c6 (a : ℕ) : Shade :=
  if a == 100 then 3 else
  if a == 168 then 0 else
  if a == 208 then 1 else
  if a == 304 then 2 else
  if a == 328 then 8 else
  if a == 388 then 6 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 1 else
  if a == 12 then 4 else
  if a == 17 then 5 else
  if a == 18 then 6 else
  if a == 20 then 0 else
  if a == 24 then 7 else
  if a == 33 then 6 else
  if a == 34 then 7 else
  if a == 65 then 7 else
  if a == 66 then 5 else
  if a == 129 then 2 else
  if a == 130 then 4 else
  if a == 257 then 4 else
  if a == 258 then 3 else
  0
def w6 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,5),(4,4),(5,1),(6,2),(8,0)} else
  if i = 1 then {(3,2),(5,5),(6,4),(7,7),(8,1)} else
  if i = 2 then {(2,7),(3,6),(6,0),(7,3),(8,5)} else
  if i = 3 then {(4,3),(5,4),(6,6),(7,5),(8,7)} else
  ∅
theorem ok6 : OK [100, 168, 208, 304, 328, 388] [(3, 20), (5, 10), (6, 129), (9, 258), (12, 130), (12, 257), (17, 66), (18, 33), (24, 34), (24, 65), (34, 65), (130, 257)] c6 w6 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c7 (a : ℕ) : Shade :=
  if a == 100 then 4 else
  if a == 168 then 0 else
  if a == 208 then 1 else
  if a == 304 then 7 else
  if a == 328 then 2 else
  if a == 388 then 8 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 5 else
  if a == 18 then 3 else
  if a == 20 then 0 else
  if a == 24 then 6 else
  if a == 33 then 6 else
  if a == 34 then 1 else
  if a == 65 then 7 else
  if a == 66 then 6 else
  if a == 129 then 2 else
  if a == 130 then 7 else
  if a == 257 then 4 else
  if a == 258 then 5 else
  0
def w7 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,7),(5,3),(6,5),(7,4),(8,6)} else
  if i = 1 then {(2,3),(3,7),(5,2),(7,6),(8,0)} else
  if i = 2 then {(2,6),(4,4),(6,3),(7,5),(8,1)} else
  if i = 3 then {(3,1),(4,2),(5,5),(6,0),(8,3)} else
  ∅
theorem ok7 : OK [100, 168, 208, 304, 328, 388] [(3, 20), (5, 34), (6, 129), (9, 18), (10, 257), (12, 17), (12, 258), (17, 258), (24, 33), (24, 66), (33, 66), (65, 130)] c7 w7 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c8 (a : ℕ) : Shade :=
  if a == 100 then 5 else
  if a == 168 then 0 else
  if a == 208 then 2 else
  if a == 304 then 8 else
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
  if a == 20 then 0 else
  if a == 24 then 6 else
  if a == 33 then 3 else
  if a == 34 then 1 else
  if a == 65 then 4 else
  if a == 66 then 6 else
  if a == 129 then 7 else
  if a == 130 then 5 else
  if a == 257 then 6 else
  if a == 258 then 7 else
  0
def w8 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,1),(5,7),(6,0),(7,4),(8,2)} else
  if i = 1 then {(4,3),(5,6),(6,7),(7,1),(8,4)} else
  if i = 2 then {(2,6),(4,7),(5,4),(6,3),(8,5)} else
  if i = 3 then {(2,7),(3,5),(5,2),(7,6),(8,0)} else
  ∅
theorem ok8 : OK [100, 168, 208, 304, 328, 388] [(3, 20), (5, 34), (6, 9), (10, 33), (12, 18), (12, 65), (17, 130), (18, 65), (24, 66), (24, 257), (66, 257), (129, 258)] c8 w8 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c9 (a : ℕ) : Shade :=
  if a == 100 then 7 else
  if a == 168 then 8 else
  if a == 208 then 0 else
  if a == 304 then 5 else
  if a == 328 then 1 else
  if a == 388 then 4 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 6 else
  if a == 18 then 7 else
  if a == 20 then 3 else
  if a == 24 then 2 else
  if a == 33 then 4 else
  if a == 34 then 1 else
  if a == 65 then 5 else
  if a == 66 then 6 else
  if a == 129 then 7 else
  if a == 130 then 5 else
  if a == 257 then 2 else
  if a == 258 then 3 else
  0
def w9 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,4),(5,0),(6,2),(7,1),(8,6)} else
  if i = 1 then {(3,7),(4,1),(5,3),(7,6),(8,0)} else
  if i = 2 then {(2,0),(3,6),(6,3),(7,2),(8,7)} else
  if i = 3 then {(2,6),(3,0),(5,2),(6,4),(7,3)} else
  ∅
theorem ok9 : OK [100, 168, 208, 304, 328, 388] [(5, 34), (6, 24), (6, 257), (9, 20), (9, 258), (10, 33), (12, 65), (12, 130), (17, 66), (18, 129), (20, 258), (24, 257), (65, 130)] c9 w9 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X25

module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X25
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c35 (a : ℕ) : Shade :=
  if a == 100 then 8 else
  if a == 168 then 0 else
  if a == 208 then 2 else
  if a == 304 then 4 else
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
  if a == 24 then 7 else
  if a == 33 then 2 else
  if a == 34 then 7 else
  if a == 65 then 7 else
  if a == 66 then 6 else
  if a == 129 then 4 else
  if a == 130 then 1 else
  if a == 257 then 6 else
  if a == 258 then 5 else
  0
def w35 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,2),(4,0),(5,1),(6,3),(7,6)} else
  if i = 1 then {(2,0),(4,1),(5,5),(6,4),(8,7)} else
  if i = 2 then {(2,7),(5,3),(6,0),(7,5),(8,2)} else
  if i = 3 then {(2,4),(5,6),(6,5),(7,7),(8,0)} else
  ∅
theorem ok35 : OK [100, 168, 208, 304, 328, 388] [(5, 130), (6, 33), (9, 18), (10, 129), (12, 17), (12, 258), (17, 258), (20, 66), (20, 257), (24, 34), (24, 65), (34, 65), (66, 257)] c35 w35 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c36 (a : ℕ) : Shade :=
  if a == 100 then 0 else
  if a == 168 then 5 else
  if a == 208 then 1 else
  if a == 304 then 2 else
  if a == 328 then 6 else
  if a == 388 then 8 else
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
  if a == 34 then 7 else
  if a == 65 then 5 else
  if a == 66 then 3 else
  if a == 129 then 2 else
  if a == 130 then 6 else
  if a == 257 then 7 else
  if a == 258 then 4 else
  0
def w36 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,7),(5,3),(6,4),(7,0),(8,1)} else
  if i = 1 then {(3,2),(5,1),(6,7),(7,4),(8,3)} else
  if i = 2 then {(2,6),(3,7),(6,2),(7,3),(8,5)} else
  if i = 3 then {(2,5),(4,6),(5,4),(7,7),(8,0)} else
  ∅
theorem ok36 : OK [100, 168, 208, 304, 328, 388] [(3, 24), (5, 10), (6, 129), (9, 20), (9, 66), (12, 17), (12, 258), (17, 258), (18, 65), (20, 66), (33, 130), (34, 257)] c36 w36 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c37 (a : ℕ) : Shade :=
  if a == 100 then 3 else
  if a == 168 then 0 else
  if a == 208 then 2 else
  if a == 304 then 8 else
  if a == 328 then 6 else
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
  if a == 24 then 7 else
  if a == 33 then 6 else
  if a == 34 then 5 else
  if a == 65 then 7 else
  if a == 66 then 1 else
  if a == 129 then 5 else
  if a == 130 then 3 else
  if a == 257 then 2 else
  if a == 258 then 7 else
  0
def w37 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,2),(4,3),(5,1),(7,6),(8,5)} else
  if i = 1 then {(2,6),(5,4),(6,0),(7,7),(8,1)} else
  if i = 2 then {(2,7),(4,1),(5,2),(6,5),(8,3)} else
  if i = 3 then {(4,5),(5,7),(6,4),(7,1),(8,0)} else
  ∅
theorem ok37 : OK [100, 168, 208, 304, 328, 388] [(3, 20), (5, 66), (6, 257), (9, 130), (10, 17), (12, 34), (12, 129), (18, 33), (24, 65), (24, 258), (34, 129), (65, 258)] c37 w37 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c38 (a : ℕ) : Shade :=
  if a == 100 then 7 else
  if a == 168 then 0 else
  if a == 208 then 8 else
  if a == 304 then 3 else
  if a == 328 then 1 else
  if a == 388 then 4 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 4 else
  if a == 18 then 5 else
  if a == 20 then 0 else
  if a == 24 then 6 else
  if a == 33 then 6 else
  if a == 34 then 1 else
  if a == 65 then 5 else
  if a == 66 then 3 else
  if a == 129 then 7 else
  if a == 130 then 6 else
  if a == 257 then 2 else
  if a == 258 then 7 else
  0
def w38 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,3),(4,1),(5,4),(6,2),(8,6)} else
  if i = 1 then {(3,2),(5,5),(6,6),(7,1),(8,0)} else
  if i = 2 then {(3,7),(4,2),(6,0),(7,3),(8,5)} else
  if i = 3 then {(2,6),(4,7),(5,2),(6,4),(7,5)} else
  ∅
theorem ok38 : OK [100, 168, 208, 304, 328, 388] [(3, 20), (5, 34), (6, 257), (9, 66), (10, 17), (12, 18), (12, 65), (18, 65), (24, 33), (24, 130), (33, 130), (129, 258)] c38 w38 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c39 (a : ℕ) : Shade :=
  if a == 100 then 4 else
  if a == 168 then 1 else
  if a == 208 then 3 else
  if a == 304 then 8 else
  if a == 328 then 2 else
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
  if a == 33 then 6 else
  if a == 34 then 3 else
  if a == 65 then 5 else
  if a == 66 then 7 else
  if a == 129 then 2 else
  if a == 130 then 5 else
  if a == 257 then 7 else
  if a == 258 then 6 else
  0
def w39 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,3),(4,5),(5,7),(7,4),(8,1)} else
  if i = 1 then {(4,2),(5,0),(6,6),(7,7),(8,4)} else
  if i = 2 then {(3,7),(5,5),(6,0),(7,6),(8,3)} else
  if i = 3 then {(3,6),(4,7),(5,2),(6,1),(8,5)} else
  ∅
theorem ok39 : OK [100, 168, 208, 304, 328, 388] [(3, 24), (5, 18), (6, 129), (9, 34), (10, 17), (12, 65), (12, 130), (20, 33), (20, 258), (33, 258), (65, 130), (66, 257)] c39 w39 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X25

module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X25
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c40 (a : ℕ) : Shade :=
  if a == 100 then 3 else
  if a == 168 then 8 else
  if a == 208 then 0 else
  if a == 304 then 2 else
  if a == 328 then 6 else
  if a == 388 then 5 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 0 else
  if a == 17 then 5 else
  if a == 18 then 6 else
  if a == 20 then 4 else
  if a == 24 then 1 else
  if a == 33 then 6 else
  if a == 34 then 1 else
  if a == 65 then 2 else
  if a == 66 then 5 else
  if a == 129 then 7 else
  if a == 130 then 3 else
  if a == 257 then 4 else
  if a == 258 then 7 else
  0
def w40 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,5),(5,7),(6,4),(7,2),(8,1)} else
  if i = 1 then {(2,7),(5,0),(6,1),(7,4),(8,3)} else
  if i = 2 then {(2,6),(3,2),(5,4),(6,7),(7,1)} else
  if i = 3 then {(3,7),(4,3),(5,5),(7,6),(8,0)} else
  ∅
theorem ok40 : OK [100, 168, 208, 304, 328, 388] [(3, 12), (5, 24), (5, 34), (6, 65), (9, 130), (10, 20), (10, 257), (17, 66), (18, 33), (20, 257), (24, 34), (129, 258)] c40 w40 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c41 (a : ℕ) : Shade :=
  if a == 100 then 5 else
  if a == 168 then 0 else
  if a == 208 then 2 else
  if a == 304 then 8 else
  if a == 328 then 7 else
  if a == 388 then 4 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 2 else
  if a == 10 then 1 else
  if a == 12 then 3 else
  if a == 17 then 4 else
  if a == 18 then 5 else
  if a == 20 then 0 else
  if a == 24 then 6 else
  if a == 33 then 7 else
  if a == 34 then 4 else
  if a == 65 then 3 else
  if a == 66 then 6 else
  if a == 129 then 6 else
  if a == 130 then 7 else
  if a == 257 then 5 else
  if a == 258 then 3 else
  0
def w41 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,6),(3,5),(5,2),(6,1),(8,0)} else
  if i = 1 then {(3,4),(5,6),(6,0),(7,3),(8,1)} else
  if i = 2 then {(4,7),(5,3),(6,4),(7,1),(8,2)} else
  if i = 3 then {(2,7),(4,3),(5,1),(7,5),(8,6)} else
  ∅
theorem ok41 : OK [100, 168, 208, 304, 328, 388] [(3, 20), (5, 10), (6, 9), (12, 65), (12, 258), (17, 34), (18, 257), (24, 66), (24, 129), (33, 130), (65, 258), (66, 129)] c41 w41 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c42 (a : ℕ) : Shade :=
  if a == 100 then 5 else
  if a == 168 then 2 else
  if a == 208 then 1 else
  if a == 304 then 8 else
  if a == 328 then 4 else
  if a == 388 then 7 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 1 else
  if a == 12 then 0 else
  if a == 17 then 4 else
  if a == 18 then 5 else
  if a == 20 then 3 else
  if a == 24 then 6 else
  if a == 33 then 7 else
  if a == 34 then 6 else
  if a == 65 then 2 else
  if a == 66 then 7 else
  if a == 129 then 6 else
  if a == 130 then 4 else
  if a == 257 then 5 else
  if a == 258 then 3 else
  0
def w42 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,5),(5,3),(6,6),(7,0),(8,2)} else
  if i = 1 then {(2,4),(5,1),(6,0),(7,3),(8,6)} else
  if i = 2 then {(3,7),(4,2),(5,0),(6,3),(8,1)} else
  if i = 3 then {(2,6),(4,7),(5,4),(7,5),(8,0)} else
  ∅
theorem ok42 : OK [100, 168, 208, 304, 328, 388] [(3, 12), (5, 10), (6, 65), (9, 20), (9, 258), (17, 130), (18, 257), (20, 258), (24, 34), (24, 129), (33, 66), (34, 129)] c42 w42 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c43 (a : ℕ) : Shade :=
  if a == 100 then 8 else
  if a == 168 then 2 else
  if a == 208 then 0 else
  if a == 304 then 7 else
  if a == 328 then 6 else
  if a == 388 then 5 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 0 else
  if a == 17 then 5 else
  if a == 18 then 3 else
  if a == 20 then 4 else
  if a == 24 then 1 else
  if a == 33 then 6 else
  if a == 34 then 5 else
  if a == 65 then 2 else
  if a == 66 then 7 else
  if a == 129 then 7 else
  if a == 130 then 6 else
  if a == 257 then 4 else
  if a == 258 then 1 else
  0
def w43 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,6),(5,0),(6,1),(7,4),(8,3)} else
  if i = 1 then {(4,2),(5,1),(6,4),(7,3),(8,0)} else
  if i = 2 then {(2,3),(3,7),(5,4),(6,5),(7,1)} else
  if i = 3 then {(2,7),(3,5),(4,6),(5,3),(8,2)} else
  ∅
theorem ok43 : OK [100, 168, 208, 304, 328, 388] [(3, 12), (5, 24), (5, 258), (6, 65), (9, 18), (10, 20), (10, 257), (17, 34), (20, 257), (24, 258), (33, 130), (66, 129)] c43 w43 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c44 (a : ℕ) : Shade :=
  if a == 100 then 4 else
  if a == 168 then 2 else
  if a == 208 then 0 else
  if a == 304 then 8 else
  if a == 328 then 6 else
  if a == 388 then 7 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 6 else
  if a == 18 then 7 else
  if a == 20 then 3 else
  if a == 24 then 1 else
  if a == 33 then 7 else
  if a == 34 then 6 else
  if a == 65 then 2 else
  if a == 66 then 3 else
  if a == 129 then 4 else
  if a == 130 then 5 else
  if a == 257 then 5 else
  if a == 258 then 1 else
  0
def w44 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,6),(5,3),(6,5),(7,1),(8,0)} else
  if i = 1 then {(4,5),(5,0),(6,1),(7,3),(8,2)} else
  if i = 2 then {(2,0),(4,2),(5,1),(6,7),(8,4)} else
  if i = 3 then {(3,7),(4,4),(5,5),(7,6),(8,3)} else
  ∅
theorem ok44 : OK [100, 168, 208, 304, 328, 388] [(5, 24), (5, 258), (6, 65), (9, 20), (9, 66), (10, 129), (12, 130), (12, 257), (17, 34), (18, 33), (20, 66), (24, 258), (130, 257)] c44 w44 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X25

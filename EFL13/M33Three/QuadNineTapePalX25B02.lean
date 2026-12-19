module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X25
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c10 (a : ℕ) : Shade :=
  if a == 100 then 6 else
  if a == 168 then 2 else
  if a == 208 then 7 else
  if a == 304 then 3 else
  if a == 328 then 0 else
  if a == 388 then 8 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 5 else
  if a == 18 then 6 else
  if a == 20 then 0 else
  if a == 24 then 1 else
  if a == 33 then 7 else
  if a == 34 then 5 else
  if a == 65 then 2 else
  if a == 66 then 3 else
  if a == 129 then 4 else
  if a == 130 then 1 else
  if a == 257 then 6 else
  if a == 258 then 7 else
  0
def w10 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,7),(5,0),(6,1),(7,5),(8,4)} else
  if i = 1 then {(2,4),(4,2),(5,1),(7,3),(8,5)} else
  if i = 2 then {(3,6),(5,4),(6,5),(7,0),(8,1)} else
  if i = 3 then {(2,3),(3,7),(4,4),(7,6),(8,2)} else
  ∅
theorem ok10 : OK [100, 168, 208, 304, 328, 388] [(3, 20), (5, 24), (5, 130), (6, 65), (9, 66), (10, 129), (12, 17), (12, 34), (17, 34), (18, 257), (24, 130), (33, 258)] c10 w10 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c11 (a : ℕ) : Shade :=
  if a == 100 then 0 else
  if a == 168 then 5 else
  if a == 208 then 1 else
  if a == 304 then 2 else
  if a == 328 then 6 else
  if a == 388 then 8 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 2 else
  if a == 10 then 3 else
  if a == 12 then 4 else
  if a == 17 then 4 else
  if a == 18 then 5 else
  if a == 20 then 3 else
  if a == 24 then 0 else
  if a == 33 then 6 else
  if a == 34 then 4 else
  if a == 65 then 5 else
  if a == 66 then 7 else
  if a == 129 then 3 else
  if a == 130 then 6 else
  if a == 257 then 7 else
  if a == 258 then 1 else
  0
def w11 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,1),(4,7),(6,3),(7,4),(8,5)} else
  if i = 1 then {(3,7),(5,1),(6,4),(7,0),(8,3)} else
  if i = 2 then {(2,6),(5,3),(6,2),(7,7),(8,4)} else
  if i = 3 then {(2,5),(4,6),(5,7),(7,2),(8,0)} else
  ∅
theorem ok11 : OK [100, 168, 208, 304, 328, 388] [(3, 24), (5, 258), (6, 9), (10, 20), (10, 129), (12, 17), (12, 34), (17, 34), (18, 65), (20, 129), (33, 130), (66, 257)] c11 w11 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c12 (a : ℕ) : Shade :=
  if a == 100 then 5 else
  if a == 168 then 6 else
  if a == 208 then 4 else
  if a == 304 then 1 else
  if a == 328 then 0 else
  if a == 388 then 8 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 1 else
  if a == 12 then 4 else
  if a == 17 then 5 else
  if a == 18 then 6 else
  if a == 20 then 3 else
  if a == 24 then 2 else
  if a == 33 then 7 else
  if a == 34 then 4 else
  if a == 65 then 6 else
  if a == 66 then 7 else
  if a == 129 then 2 else
  if a == 130 then 3 else
  if a == 257 then 4 else
  if a == 258 then 5 else
  0
def w12 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,0),(5,2),(6,3),(7,1),(8,7)} else
  if i = 1 then {(2,7),(5,0),(6,2),(7,5),(8,3)} else
  if i = 2 then {(2,0),(3,5),(5,3),(7,7),(8,6)} else
  if i = 3 then {(2,6),(3,7),(6,1),(7,0),(8,2)} else
  ∅
theorem ok12 : OK [100, 168, 208, 304, 328, 388] [(5, 10), (6, 24), (6, 129), (9, 20), (9, 130), (12, 34), (12, 257), (17, 258), (18, 65), (20, 130), (24, 129), (33, 66), (34, 257)] c12 w12 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c13 (a : ℕ) : Shade :=
  if a == 100 then 0 else
  if a == 168 then 2 else
  if a == 208 then 1 else
  if a == 304 then 4 else
  if a == 328 then 8 else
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
  if a == 24 then 0 else
  if a == 33 then 7 else
  if a == 34 then 6 else
  if a == 65 then 6 else
  if a == 66 then 5 else
  if a == 129 then 4 else
  if a == 130 then 7 else
  if a == 257 then 2 else
  if a == 258 then 1 else
  0
def w13 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,7),(5,3),(6,4),(7,6),(8,5)} else
  if i = 1 then {(3,1),(4,7),(5,5),(6,3),(8,6)} else
  if i = 2 then {(2,7),(4,2),(5,1),(7,5),(8,0)} else
  if i = 3 then {(2,4),(3,6),(6,2),(7,0),(8,7)} else
  ∅
theorem ok13 : OK [100, 168, 208, 304, 328, 388] [(3, 24), (5, 258), (6, 257), (9, 18), (10, 129), (12, 17), (12, 66), (17, 66), (20, 34), (20, 65), (33, 130), (34, 65)] c13 w13 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c14 (a : ℕ) : Shade :=
  if a == 100 then 5 else
  if a == 168 then 8 else
  if a == 208 then 1 else
  if a == 304 then 2 else
  if a == 328 then 0 else
  if a == 388 then 3 else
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
  if a == 33 then 7 else
  if a == 34 then 4 else
  if a == 65 then 2 else
  if a == 66 then 3 else
  if a == 129 then 6 else
  if a == 130 then 7 else
  if a == 257 then 4 else
  if a == 258 then 5 else
  0
def w14 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,2),(5,3),(6,7),(7,4),(8,6)} else
  if i = 1 then {(3,6),(4,3),(5,1),(6,4),(7,0)} else
  if i = 2 then {(2,7),(4,4),(5,6),(7,5),(8,1)} else
  if i = 3 then {(2,6),(3,5),(5,0),(7,2),(8,7)} else
  ∅
theorem ok14 : OK [100, 168, 208, 304, 328, 388] [(3, 20), (5, 10), (6, 65), (9, 66), (12, 34), (12, 257), (17, 258), (18, 129), (24, 33), (24, 130), (33, 130), (34, 257)] c14 w14 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X25

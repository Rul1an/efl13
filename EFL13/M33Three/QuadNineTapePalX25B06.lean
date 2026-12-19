module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X25
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c30 (a : ℕ) : Shade :=
  if a == 100 then 3 else
  if a == 168 then 5 else
  if a == 208 then 1 else
  if a == 304 then 8 else
  if a == 328 then 2 else
  if a == 388 then 0 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 1 else
  if a == 12 then 4 else
  if a == 17 then 4 else
  if a == 18 then 5 else
  if a == 20 then 6 else
  if a == 24 then 0 else
  if a == 33 then 6 else
  if a == 34 then 7 else
  if a == 65 then 7 else
  if a == 66 then 6 else
  if a == 129 then 2 else
  if a == 130 then 4 else
  if a == 257 then 5 else
  if a == 258 then 3 else
  0
def w30 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,2),(5,1),(6,0),(7,6),(8,7)} else
  if i = 1 then {(2,5),(4,3),(5,2),(7,7),(8,4)} else
  if i = 2 then {(2,7),(5,0),(6,4),(7,3),(8,6)} else
  if i = 3 then {(3,6),(4,7),(5,4),(6,5),(8,1)} else
  ∅
theorem ok30 : OK [100, 168, 208, 304, 328, 388] [(3, 24), (5, 10), (6, 129), (9, 258), (12, 17), (12, 130), (17, 130), (18, 257), (20, 33), (20, 66), (33, 66), (34, 65)] c30 w30 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c31 (a : ℕ) : Shade :=
  if a == 100 then 3 else
  if a == 168 then 6 else
  if a == 208 then 0 else
  if a == 304 then 4 else
  if a == 328 then 1 else
  if a == 388 then 8 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 6 else
  if a == 18 then 1 else
  if a == 20 then 7 else
  if a == 24 then 2 else
  if a == 33 then 7 else
  if a == 34 then 5 else
  if a == 65 then 4 else
  if a == 66 then 7 else
  if a == 129 then 5 else
  if a == 130 then 3 else
  if a == 257 then 2 else
  if a == 258 then 6 else
  0
def w31 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,6),(5,0),(6,2),(7,7),(8,5)} else
  if i = 1 then {(3,7),(4,3),(5,1),(7,4),(8,0)} else
  if i = 2 then {(2,0),(4,5),(6,6),(7,2),(8,3)} else
  if i = 3 then {(2,4),(3,0),(5,2),(7,1),(8,7)} else
  ∅
theorem ok31 : OK [100, 168, 208, 304, 328, 388] [(5, 18), (6, 24), (6, 257), (9, 130), (10, 65), (12, 34), (12, 129), (17, 258), (20, 33), (20, 66), (24, 257), (33, 66), (34, 129)] c31 w31 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c32 (a : ℕ) : Shade :=
  if a == 100 then 8 else
  if a == 168 then 0 else
  if a == 208 then 3 else
  if a == 304 then 2 else
  if a == 328 then 6 else
  if a == 388 then 5 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 2 else
  if a == 10 then 3 else
  if a == 12 then 4 else
  if a == 17 then 5 else
  if a == 18 then 6 else
  if a == 20 then 7 else
  if a == 24 then 1 else
  if a == 33 then 4 else
  if a == 34 then 7 else
  if a == 65 then 7 else
  if a == 66 then 5 else
  if a == 129 then 6 else
  if a == 130 then 4 else
  if a == 257 then 3 else
  if a == 258 then 1 else
  0
def w32 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,5),(5,3),(6,1),(7,7),(8,4)} else
  if i = 1 then {(2,6),(4,0),(5,5),(6,4),(7,1)} else
  if i = 2 then {(4,4),(5,1),(6,0),(7,2),(8,7)} else
  if i = 3 then {(2,3),(3,7),(5,6),(6,2),(8,0)} else
  ∅
theorem ok32 : OK [100, 168, 208, 304, 328, 388] [(5, 24), (5, 258), (6, 9), (10, 257), (12, 33), (12, 130), (17, 66), (18, 129), (20, 34), (20, 65), (24, 258), (33, 130), (34, 65)] c32 w32 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c33 (a : ℕ) : Shade :=
  if a == 100 then 3 else
  if a == 168 then 6 else
  if a == 208 then 2 else
  if a == 304 then 8 else
  if a == 328 then 0 else
  if a == 388 then 7 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 6 else
  if a == 18 then 7 else
  if a == 20 then 0 else
  if a == 24 then 1 else
  if a == 33 then 4 else
  if a == 34 then 1 else
  if a == 65 then 7 else
  if a == 66 then 5 else
  if a == 129 then 5 else
  if a == 130 then 3 else
  if a == 257 then 2 else
  if a == 258 then 6 else
  0
def w33 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,4),(3,2),(5,7),(7,0),(8,1)} else
  if i = 1 then {(4,3),(5,0),(6,1),(7,4),(8,5)} else
  if i = 2 then {(2,6),(4,5),(5,2),(6,4),(7,1)} else
  if i = 3 then {(3,7),(4,4),(5,5),(6,6),(8,3)} else
  ∅
theorem ok33 : OK [100, 168, 208, 304, 328, 388] [(3, 20), (5, 24), (5, 34), (6, 257), (9, 130), (10, 33), (12, 66), (12, 129), (17, 258), (18, 65), (24, 34), (66, 129)] c33 w33 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c34 (a : ℕ) : Shade :=
  if a == 100 then 4 else
  if a == 168 then 2 else
  if a == 208 then 0 else
  if a == 304 then 8 else
  if a == 328 then 1 else
  if a == 388 then 5 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 0 else
  if a == 17 then 4 else
  if a == 18 then 5 else
  if a == 20 then 6 else
  if a == 24 then 7 else
  if a == 33 then 5 else
  if a == 34 then 1 else
  if a == 65 then 2 else
  if a == 66 then 6 else
  if a == 129 then 6 else
  if a == 130 then 7 else
  if a == 257 then 7 else
  if a == 258 then 3 else
  0
def w34 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,3),(4,1),(5,0),(6,5),(8,2)} else
  if i = 1 then {(4,2),(5,6),(6,7),(7,3),(8,4)} else
  if i = 2 then {(3,6),(5,7),(6,3),(7,1),(8,0)} else
  if i = 3 then {(2,7),(3,5),(5,3),(7,4),(8,6)} else
  ∅
theorem ok34 : OK [100, 168, 208, 304, 328, 388] [(3, 12), (5, 34), (6, 65), (9, 258), (10, 17), (18, 33), (20, 66), (20, 129), (24, 130), (24, 257), (66, 129), (130, 257)] c34 w34 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X25

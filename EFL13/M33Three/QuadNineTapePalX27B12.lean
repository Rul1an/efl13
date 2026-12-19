module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X27
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c60 (a : ℕ) : Shade :=
  if a == 104 then 1 else
  if a == 176 then 3 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 2 else
  if a == 392 then 5 else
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
  if a == 33 then 6 else
  if a == 34 then 5 else
  if a == 65 then 3 else
  if a == 68 then 5 else
  if a == 129 then 7 else
  if a == 132 then 0 else
  if a == 257 then 4 else
  if a == 258 then 6 else
  0
def w60 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,0),(5,7),(6,6),(7,4),(8,1)} else
  if i = 1 then {(3,0),(5,4),(6,7),(7,1),(8,3)} else
  if i = 2 then {(1,1),(3,6),(5,0),(6,4),(7,2)} else
  if i = 3 then {(1,7),(4,1),(5,2),(6,0),(7,6)} else
  ∅
theorem ok60 : OK [104, 176, 194, 292, 336, 392] [(3, 132), (6, 9), (10, 65), (12, 18), (12, 257), (17, 34), (17, 68), (18, 257), (20, 33), (20, 258), (24, 129), (33, 258), (34, 68)] c60 w60 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c61 (a : ℕ) : Shade :=
  if a == 104 then 2 else
  if a == 176 then 5 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 0 else
  if a == 392 then 6 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 2 else
  if a == 18 then 1 else
  if a == 20 then 6 else
  if a == 24 then 7 else
  if a == 33 then 6 else
  if a == 34 then 3 else
  if a == 65 then 5 else
  if a == 68 then 3 else
  if a == 129 then 4 else
  if a == 132 then 0 else
  if a == 257 then 7 else
  if a == 258 then 5 else
  0
def w61 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,6),(2,4),(5,0),(6,7),(8,1)} else
  if i = 1 then {(4,3),(5,7),(6,4),(7,1),(8,2)} else
  if i = 2 then {(3,0),(5,1),(6,6),(7,3),(8,4)} else
  if i = 3 then {(2,7),(3,1),(5,4),(7,2),(8,3)} else
  ∅
theorem ok61 : OK [104, 176, 194, 292, 336, 392] [(3, 132), (5, 18), (6, 17), (9, 34), (9, 68), (10, 129), (12, 65), (12, 258), (20, 33), (24, 257), (34, 68), (65, 258)] c61 w61 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c62 (a : ℕ) : Shade :=
  if a == 104 then 1 else
  if a == 176 then 0 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 3 else
  if a == 392 then 6 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 0 else
  if a == 17 then 5 else
  if a == 18 then 1 else
  if a == 20 then 4 else
  if a == 24 then 2 else
  if a == 33 then 6 else
  if a == 34 then 3 else
  if a == 65 then 4 else
  if a == 68 then 6 else
  if a == 129 then 2 else
  if a == 132 then 7 else
  if a == 257 then 7 else
  if a == 258 then 5 else
  0
def w62 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,3),(3,7),(5,4),(6,5),(8,2)} else
  if i = 1 then {(1,6),(4,7),(6,2),(7,3),(8,0)} else
  if i = 2 then {(2,5),(5,2),(6,0),(7,4),(8,1)} else
  if i = 3 then {(3,5),(4,6),(6,7),(7,1),(8,4)} else
  ∅
theorem ok62 : OK [104, 176, 194, 292, 336, 392] [(3, 12), (5, 18), (6, 24), (6, 129), (9, 34), (10, 20), (10, 65), (17, 258), (20, 65), (24, 129), (33, 68), (132, 257)] c62 w62 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c63 (a : ℕ) : Shade :=
  if a == 104 then 1 else
  if a == 176 then 7 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 2 else
  if a == 392 then 0 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 5 else
  if a == 18 then 1 else
  if a == 20 then 3 else
  if a == 24 then 6 else
  if a == 33 then 2 else
  if a == 34 then 5 else
  if a == 65 then 4 else
  if a == 68 then 6 else
  if a == 129 then 6 else
  if a == 132 then 4 else
  if a == 257 then 7 else
  if a == 258 then 3 else
  0
def w63 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,7),(5,0),(6,5),(7,3),(8,6)} else
  if i = 1 then {(2,7),(5,3),(6,0),(7,1),(8,5)} else
  if i = 2 then {(1,6),(3,2),(6,7),(7,5),(8,1)} else
  if i = 3 then {(1,7),(4,0),(5,4),(6,3),(7,2)} else
  ∅
theorem ok63 : OK [104, 176, 194, 292, 336, 392] [(5, 18), (6, 33), (9, 20), (9, 258), (10, 65), (10, 132), (12, 17), (12, 34), (17, 34), (20, 258), (24, 68), (24, 129), (65, 132), (68, 129)] c63 w63 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X27

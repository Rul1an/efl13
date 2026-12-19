module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X27
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c45 (a : ℕ) : Shade :=
  if a == 104 then 0 else
  if a == 176 then 7 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 4 else
  if a == 392 then 5 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 2 else
  if a == 10 then 3 else
  if a == 12 then 4 else
  if a == 17 then 5 else
  if a == 18 then 6 else
  if a == 20 then 3 else
  if a == 24 then 1 else
  if a == 33 then 3 else
  if a == 34 then 5 else
  if a == 65 then 7 else
  if a == 68 then 6 else
  if a == 129 then 4 else
  if a == 132 then 0 else
  if a == 257 then 6 else
  if a == 258 then 7 else
  0
def w45 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,7),(5,2),(6,1),(7,6),(8,3)} else
  if i = 1 then {(2,7),(4,2),(5,4),(6,5),(7,1)} else
  if i = 2 then {(1,1),(5,6),(6,3),(7,2),(8,0)} else
  if i = 3 then {(1,4),(4,0),(5,1),(6,2),(7,3)} else
  ∅
theorem ok45 : OK [104, 176, 194, 292, 336, 392] [(3, 132), (5, 24), (6, 9), (10, 20), (10, 33), (12, 129), (17, 34), (18, 68), (18, 257), (20, 33), (65, 258), (68, 257)] c45 w45 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c46 (a : ℕ) : Shade :=
  if a == 104 then 0 else
  if a == 176 then 1 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 2 else
  if a == 392 then 7 else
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
  if a == 33 then 5 else
  if a == 34 then 7 else
  if a == 65 then 7 else
  if a == 68 then 4 else
  if a == 129 then 3 else
  if a == 132 then 6 else
  if a == 257 then 6 else
  if a == 258 then 4 else
  0
def w46 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,7),(3,5),(6,1),(7,2),(8,0)} else
  if i = 1 then {(3,4),(5,2),(6,6),(7,5),(8,3)} else
  if i = 2 then {(4,3),(5,6),(6,5),(7,4),(8,1)} else
  if i = 3 then {(4,7),(5,4),(6,3),(7,0),(8,5)} else
  ∅
theorem ok46 : OK [104, 176, 194, 292, 336, 392] [(3, 20), (5, 10), (6, 9), (12, 129), (17, 68), (17, 258), (18, 33), (24, 132), (24, 257), (34, 65), (68, 258), (132, 257)] c46 w46 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c47 (a : ℕ) : Shade :=
  if a == 104 then 1 else
  if a == 176 then 2 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 5 else
  if a == 392 then 0 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 4 else
  if a == 18 then 3 else
  if a == 20 then 6 else
  if a == 24 then 7 else
  if a == 33 then 6 else
  if a == 34 then 5 else
  if a == 65 then 2 else
  if a == 68 then 0 else
  if a == 129 then 5 else
  if a == 132 then 3 else
  if a == 257 then 7 else
  if a == 258 then 1 else
  0
def w47 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,1),(5,0),(6,4),(7,6),(8,3)} else
  if i = 1 then {(4,0),(5,4),(6,7),(7,1),(8,6)} else
  if i = 2 then {(2,7),(3,2),(5,3),(6,6),(8,4)} else
  if i = 3 then {(3,6),(5,7),(6,3),(7,4),(8,2)} else
  ∅
theorem ok47 : OK [104, 176, 194, 292, 336, 392] [(3, 68), (5, 258), (6, 65), (9, 18), (9, 132), (10, 17), (12, 34), (12, 129), (18, 132), (20, 33), (24, 257), (34, 129)] c47 w47 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c48 (a : ℕ) : Shade :=
  if a == 104 then 4 else
  if a == 176 then 1 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 2 else
  if a == 392 then 0 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 2 else
  if a == 10 then 1 else
  if a == 12 then 3 else
  if a == 17 then 4 else
  if a == 18 then 5 else
  if a == 20 then 6 else
  if a == 24 then 7 else
  if a == 33 then 7 else
  if a == 34 then 6 else
  if a == 65 then 5 else
  if a == 68 then 0 else
  if a == 129 then 3 else
  if a == 132 then 4 else
  if a == 257 then 6 else
  if a == 258 then 4 else
  0
def w48 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,5),(4,0),(5,3),(6,1),(7,6)} else
  if i = 1 then {(1,3),(2,5),(5,0),(7,7),(8,1)} else
  if i = 2 then {(4,3),(5,5),(6,6),(7,2),(8,7)} else
  if i = 3 then {(3,6),(5,2),(6,7),(7,5),(8,3)} else
  ∅
theorem ok48 : OK [104, 176, 194, 292, 336, 392] [(3, 68), (5, 10), (6, 9), (12, 129), (17, 132), (17, 258), (18, 65), (20, 34), (20, 257), (24, 33), (34, 257), (132, 258)] c48 w48 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c49 (a : ℕ) : Shade :=
  if a == 104 then 5 else
  if a == 176 then 0 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 1 else
  if a == 392 then 2 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 1 else
  if a == 12 then 0 else
  if a == 17 then 4 else
  if a == 18 then 5 else
  if a == 20 then 6 else
  if a == 24 then 7 else
  if a == 33 then 7 else
  if a == 34 then 4 else
  if a == 65 then 2 else
  if a == 68 then 3 else
  if a == 129 then 6 else
  if a == 132 then 5 else
  if a == 257 then 5 else
  if a == 258 then 6 else
  0
def w49 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,6),(5,1),(6,4),(7,3),(8,7)} else
  if i = 1 then {(3,4),(5,6),(6,7),(7,1),(8,3)} else
  if i = 2 then {(1,3),(4,2),(6,0),(7,7),(8,4)} else
  if i = 3 then {(4,3),(5,2),(6,6),(7,4),(8,0)} else
  ∅
theorem ok49 : OK [104, 176, 194, 292, 336, 392] [(3, 12), (5, 10), (6, 65), (9, 68), (17, 34), (18, 132), (18, 257), (20, 129), (20, 258), (24, 33), (129, 258), (132, 257)] c49 w49 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X27

module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X27
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c50 (a : ℕ) : Shade :=
  if a == 104 then 6 else
  if a == 176 then 2 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 1 else
  if a == 392 then 0 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 1 else
  if a == 12 then 4 else
  if a == 17 then 5 else
  if a == 18 then 6 else
  if a == 20 then 3 else
  if a == 24 then 7 else
  if a == 33 then 4 else
  if a == 34 then 3 else
  if a == 65 then 2 else
  if a == 68 then 0 else
  if a == 129 then 6 else
  if a == 132 then 7 else
  if a == 257 then 7 else
  if a == 258 then 4 else
  0
def w50 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,4),(5,5),(6,7),(7,1),(8,6)} else
  if i = 1 then {(1,7),(4,0),(5,1),(6,4),(7,5)} else
  if i = 2 then {(3,2),(5,7),(6,3),(7,4),(8,5)} else
  if i = 3 then {(2,6),(3,5),(5,0),(7,3),(8,2)} else
  ∅
theorem ok50 : OK [104, 176, 194, 292, 336, 392] [(3, 68), (5, 10), (6, 65), (9, 20), (9, 34), (12, 33), (12, 258), (18, 129), (20, 34), (24, 132), (24, 257), (33, 258), (132, 257)] c50 w50 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c51 (a : ℕ) : Shade :=
  if a == 104 then 7 else
  if a == 176 then 1 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 6 else
  if a == 392 then 5 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 1 else
  if a == 12 then 4 else
  if a == 17 then 2 else
  if a == 18 then 3 else
  if a == 20 then 5 else
  if a == 24 then 0 else
  if a == 33 then 6 else
  if a == 34 then 4 else
  if a == 65 then 5 else
  if a == 68 then 3 else
  if a == 129 then 7 else
  if a == 132 then 6 else
  if a == 257 then 4 else
  if a == 258 then 7 else
  0
def w51 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,5),(4,4),(6,1),(7,2),(8,0)} else
  if i = 1 then {(2,7),(3,2),(5,3),(7,0),(8,1)} else
  if i = 2 then {(1,6),(5,5),(6,0),(7,3),(8,2)} else
  if i = 3 then {(3,6),(4,7),(5,2),(6,4),(8,3)} else
  ∅
theorem ok51 : OK [104, 176, 194, 292, 336, 392] [(3, 24), (5, 10), (6, 17), (9, 18), (9, 68), (12, 34), (12, 257), (18, 68), (20, 65), (33, 132), (34, 257), (129, 258)] c51 w51 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c52 (a : ℕ) : Shade :=
  if a == 104 then 0 else
  if a == 176 then 2 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 6 else
  if a == 392 then 5 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 2 else
  if a == 10 then 3 else
  if a == 12 then 4 else
  if a == 17 then 4 else
  if a == 18 then 5 else
  if a == 20 then 0 else
  if a == 24 then 1 else
  if a == 33 then 3 else
  if a == 34 then 6 else
  if a == 65 then 5 else
  if a == 68 then 3 else
  if a == 129 then 6 else
  if a == 132 then 7 else
  if a == 257 then 7 else
  if a == 258 then 4 else
  0
def w52 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,6),(5,4),(6,7),(7,3),(8,1)} else
  if i = 1 then {(4,3),(5,7),(6,4),(7,1),(8,0)} else
  if i = 2 then {(1,7),(5,1),(6,2),(7,0),(8,3)} else
  if i = 3 then {(3,7),(5,5),(6,1),(7,4),(8,2)} else
  ∅
theorem ok52 : OK [104, 176, 194, 292, 336, 392] [(3, 20), (5, 24), (6, 9), (10, 33), (10, 68), (12, 17), (12, 258), (17, 258), (18, 65), (33, 68), (34, 129), (132, 257)] c52 w52 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c53 (a : ℕ) : Shade :=
  if a == 104 then 6 else
  if a == 176 then 3 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 1 else
  if a == 392 then 0 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 6 else
  if a == 18 then 5 else
  if a == 20 then 0 else
  if a == 24 then 2 else
  if a == 33 then 5 else
  if a == 34 then 1 else
  if a == 65 then 2 else
  if a == 68 then 7 else
  if a == 129 then 4 else
  if a == 132 then 6 else
  if a == 257 then 7 else
  if a == 258 then 3 else
  0
def w53 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,6),(4,4),(6,0),(7,7),(8,2)} else
  if i = 1 then {(3,1),(5,2),(6,4),(7,5),(8,6)} else
  if i = 2 then {(4,7),(5,4),(6,3),(7,1),(8,5)} else
  if i = 3 then {(1,7),(5,0),(6,5),(7,2),(8,4)} else
  ∅
theorem ok53 : OK [104, 176, 194, 292, 336, 392] [(3, 20), (5, 34), (6, 24), (6, 65), (9, 258), (10, 129), (12, 18), (12, 33), (17, 132), (18, 33), (24, 65), (68, 257)] c53 w53 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c54 (a : ℕ) : Shade :=
  if a == 104 then 5 else
  if a == 176 then 1 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 2 else
  if a == 392 then 6 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 1 else
  if a == 12 then 4 else
  if a == 17 then 4 else
  if a == 18 then 3 else
  if a == 20 then 5 else
  if a == 24 then 0 else
  if a == 33 then 2 else
  if a == 34 then 6 else
  if a == 65 then 6 else
  if a == 68 then 7 else
  if a == 129 then 5 else
  if a == 132 then 3 else
  if a == 257 then 7 else
  if a == 258 then 4 else
  0
def w54 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,7),(5,4),(6,1),(7,0),(8,3)} else
  if i = 1 then {(1,5),(5,3),(6,0),(7,7),(8,1)} else
  if i = 2 then {(4,6),(5,7),(6,4),(7,2),(8,0)} else
  if i = 3 then {(1,7),(3,2),(5,0),(6,3),(7,4)} else
  ∅
theorem ok54 : OK [104, 176, 194, 292, 336, 392] [(3, 24), (5, 10), (6, 33), (9, 18), (9, 132), (12, 17), (12, 258), (17, 258), (18, 132), (20, 129), (34, 65), (68, 257)] c54 w54 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X27

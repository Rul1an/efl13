module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X27
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c20 (a : ℕ) : Shade :=
  if a == 104 then 1 else
  if a == 176 then 2 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 4 else
  if a == 392 then 0 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 2 else
  if a == 10 then 3 else
  if a == 12 then 4 else
  if a == 17 then 3 else
  if a == 18 then 1 else
  if a == 20 then 5 else
  if a == 24 then 6 else
  if a == 33 then 4 else
  if a == 34 then 7 else
  if a == 65 then 5 else
  if a == 68 then 0 else
  if a == 129 then 7 else
  if a == 132 then 3 else
  if a == 257 then 6 else
  if a == 258 then 5 else
  0
def w20 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,0),(5,6),(6,3),(7,5),(8,7)} else
  if i = 1 then {(3,7),(5,5),(6,6),(7,4),(8,3)} else
  if i = 2 then {(3,5),(4,7),(5,3),(7,1),(8,2)} else
  if i = 3 then {(1,4),(5,0),(6,2),(7,6),(8,1)} else
  ∅
theorem ok20 : OK [104, 176, 194, 292, 336, 392] [(3, 68), (5, 18), (6, 9), (10, 17), (10, 132), (12, 33), (17, 132), (20, 65), (20, 258), (24, 257), (34, 129), (65, 258)] c20 w20 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c21 (a : ℕ) : Shade :=
  if a == 104 then 2 else
  if a == 176 then 7 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 5 else
  if a == 392 then 1 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 2 else
  if a == 18 then 6 else
  if a == 20 then 4 else
  if a == 24 then 0 else
  if a == 33 then 6 else
  if a == 34 then 1 else
  if a == 65 then 7 else
  if a == 68 then 0 else
  if a == 129 then 5 else
  if a == 132 then 3 else
  if a == 257 then 4 else
  if a == 258 then 7 else
  0
def w21 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,3),(5,5),(6,4),(7,2),(8,0)} else
  if i = 1 then {(1,5),(5,4),(6,6),(7,0),(8,3)} else
  if i = 2 then {(2,7),(3,6),(4,3),(6,1),(8,2)} else
  if i = 3 then {(3,7),(4,1),(5,3),(7,4),(8,6)} else
  ∅
theorem ok21 : OK [104, 176, 194, 292, 336, 392] [(3, 24), (3, 68), (5, 34), (6, 17), (9, 132), (10, 20), (10, 257), (12, 129), (18, 33), (20, 257), (24, 68), (65, 258)] c21 w21 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c22 (a : ℕ) : Shade :=
  if a == 104 then 2 else
  if a == 176 then 7 else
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
  if a == 17 then 2 else
  if a == 18 then 1 else
  if a == 20 then 4 else
  if a == 24 then 6 else
  if a == 33 then 6 else
  if a == 34 then 5 else
  if a == 65 then 7 else
  if a == 68 then 0 else
  if a == 129 then 5 else
  if a == 132 then 3 else
  if a == 257 then 4 else
  if a == 258 then 3 else
  0
def w22 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,7),(5,0),(6,6),(7,1),(8,2)} else
  if i = 1 then {(4,3),(5,4),(6,1),(7,2),(8,6)} else
  if i = 2 then {(3,7),(4,0),(6,3),(7,4),(8,1)} else
  if i = 3 then {(3,1),(5,3),(6,4),(7,6),(8,7)} else
  ∅
theorem ok22 : OK [104, 176, 194, 292, 336, 392] [(3, 68), (5, 18), (6, 17), (9, 132), (9, 258), (10, 20), (10, 257), (12, 34), (12, 129), (20, 257), (24, 33), (34, 129), (132, 258)] c22 w22 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c23 (a : ℕ) : Shade :=
  if a == 104 then 2 else
  if a == 176 then 0 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 1 else
  if a == 392 then 6 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 1 else
  if a == 12 then 0 else
  if a == 17 then 2 else
  if a == 18 then 4 else
  if a == 20 then 3 else
  if a == 24 then 5 else
  if a == 33 then 6 else
  if a == 34 then 3 else
  if a == 65 then 7 else
  if a == 68 then 6 else
  if a == 129 then 4 else
  if a == 132 then 7 else
  if a == 257 then 5 else
  if a == 258 then 7 else
  0
def w23 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,6),(3,4),(5,7),(6,0),(7,2)} else
  if i = 1 then {(4,6),(5,1),(6,3),(7,5),(8,4)} else
  if i = 2 then {(3,7),(5,5),(6,4),(7,3),(8,2)} else
  if i = 3 then {(4,7),(5,4),(6,5),(7,1),(8,3)} else
  ∅
theorem ok23 : OK [104, 176, 194, 292, 336, 392] [(3, 12), (5, 10), (6, 17), (9, 20), (9, 34), (18, 129), (20, 34), (24, 257), (33, 68), (65, 132), (65, 258), (132, 258)] c23 w23 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c24 (a : ℕ) : Shade :=
  if a == 104 then 2 else
  if a == 176 then 5 else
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
  if a == 17 then 4 else
  if a == 18 then 6 else
  if a == 20 then 0 else
  if a == 24 then 7 else
  if a == 33 then 6 else
  if a == 34 then 1 else
  if a == 65 then 5 else
  if a == 68 then 4 else
  if a == 129 then 7 else
  if a == 132 then 3 else
  if a == 257 then 2 else
  if a == 258 then 3 else
  0
def w24 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,2),(5,4),(6,3),(7,6),(8,5)} else
  if i = 1 then {(3,1),(5,3),(6,6),(7,4),(8,7)} else
  if i = 2 then {(4,3),(5,0),(6,7),(7,1),(8,4)} else
  if i = 3 then {(1,5),(3,6),(5,7),(6,0),(7,2)} else
  ∅
theorem ok24 : OK [104, 176, 194, 292, 336, 392] [(3, 20), (5, 34), (6, 257), (9, 132), (9, 258), (10, 17), (10, 68), (12, 65), (17, 68), (18, 33), (24, 129), (132, 258)] c24 w24 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X27

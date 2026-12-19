module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X27
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c30 (a : ℕ) : Shade :=
  if a == 104 then 2 else
  if a == 176 then 5 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 1 else
  if a == 392 then 7 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 2 else
  if a == 18 then 3 else
  if a == 20 then 0 else
  if a == 24 then 6 else
  if a == 33 then 6 else
  if a == 34 then 7 else
  if a == 65 then 7 else
  if a == 68 then 4 else
  if a == 129 then 4 else
  if a == 132 then 6 else
  if a == 257 then 5 else
  if a == 258 then 6 else
  0
def w30 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,1),(5,4),(6,6),(7,3),(8,0)} else
  if i = 1 then {(2,7),(5,0),(6,3),(7,1),(8,2)} else
  if i = 2 then {(1,5),(2,3),(5,1),(7,0),(8,4)} else
  if i = 3 then {(1,1),(3,0),(4,7),(6,5),(7,2)} else
  ∅
theorem ok30 : OK [104, 176, 194, 292, 336, 392] [(3, 20), (6, 17), (9, 18), (10, 68), (10, 129), (12, 257), (24, 33), (24, 132), (24, 258), (33, 132), (33, 258), (34, 65), (68, 129), (132, 258)] c30 w30 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c31 (a : ℕ) : Shade :=
  if a == 104 then 2 else
  if a == 176 then 0 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 4 else
  if a == 392 then 1 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 0 else
  if a == 17 then 5 else
  if a == 18 then 6 else
  if a == 20 then 3 else
  if a == 24 then 7 else
  if a == 33 then 6 else
  if a == 34 then 3 else
  if a == 65 then 7 else
  if a == 68 then 5 else
  if a == 129 then 4 else
  if a == 132 then 6 else
  if a == 257 then 2 else
  if a == 258 then 5 else
  0
def w31 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,1),(5,4),(6,6),(7,2),(8,0)} else
  if i = 1 then {(2,4),(5,1),(6,0),(7,7),(8,3)} else
  if i = 2 then {(3,6),(5,5),(6,1),(7,3),(8,7)} else
  if i = 3 then {(4,2),(5,7),(6,3),(7,5),(8,6)} else
  ∅
theorem ok31 : OK [104, 176, 194, 292, 336, 392] [(3, 12), (6, 257), (9, 20), (9, 34), (10, 129), (17, 68), (17, 258), (18, 33), (18, 132), (20, 34), (24, 65), (33, 132), (68, 258)] c31 w31 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c32 (a : ℕ) : Shade :=
  if a == 104 then 0 else
  if a == 176 then 3 else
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
  if a == 20 then 7 else
  if a == 24 then 1 else
  if a == 33 then 4 else
  if a == 34 then 5 else
  if a == 65 then 6 else
  if a == 68 then 3 else
  if a == 129 then 7 else
  if a == 132 then 0 else
  if a == 257 then 3 else
  if a == 258 then 7 else
  0
def w32 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,5),(4,2),(5,6),(7,4),(8,1)} else
  if i = 1 then {(4,0),(5,2),(6,5),(7,1),(8,6)} else
  if i = 2 then {(2,6),(3,7),(5,1),(6,2),(8,0)} else
  if i = 3 then {(1,4),(3,6),(5,7),(6,1),(7,2)} else
  ∅
theorem ok32 : OK [104, 176, 194, 292, 336, 392] [(3, 132), (5, 24), (6, 9), (10, 68), (10, 257), (12, 33), (17, 34), (18, 65), (20, 129), (20, 258), (68, 257), (129, 258)] c32 w32 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c33 (a : ℕ) : Shade :=
  if a == 104 then 1 else
  if a == 176 then 2 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 4 else
  if a == 392 then 6 else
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
  if a == 33 then 4 else
  if a == 34 then 3 else
  if a == 65 then 2 else
  if a == 68 then 6 else
  if a == 129 then 5 else
  if a == 132 then 7 else
  if a == 257 then 7 else
  if a == 258 then 1 else
  0
def w33 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,2),(5,7),(6,5),(7,1),(8,0)} else
  if i = 1 then {(1,6),(3,7),(6,0),(7,3),(8,5)} else
  if i = 2 then {(4,1),(5,6),(6,7),(7,4),(8,3)} else
  if i = 3 then {(2,4),(5,5),(6,3),(7,0),(8,2)} else
  ∅
theorem ok33 : OK [104, 176, 194, 292, 336, 392] [(3, 24), (5, 258), (6, 65), (9, 20), (9, 34), (10, 33), (12, 129), (17, 68), (18, 132), (18, 257), (20, 34), (132, 257)] c33 w33 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c34 (a : ℕ) : Shade :=
  if a == 104 then 6 else
  if a == 176 then 3 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 0 else
  if a == 392 then 2 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 4 else
  if a == 18 then 6 else
  if a == 20 then 7 else
  if a == 24 then 1 else
  if a == 33 then 7 else
  if a == 34 then 1 else
  if a == 65 then 2 else
  if a == 68 then 3 else
  if a == 129 then 6 else
  if a == 132 then 0 else
  if a == 257 then 5 else
  if a == 258 then 3 else
  0
def w34 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,4),(3,0),(5,2),(6,7),(8,1)} else
  if i = 1 then {(4,5),(5,0),(6,4),(7,1),(8,7)} else
  if i = 2 then {(3,7),(4,2),(5,4),(7,5),(8,6)} else
  if i = 3 then {(2,6),(5,5),(6,1),(7,7),(8,4)} else
  ∅
theorem ok34 : OK [104, 176, 194, 292, 336, 392] [(3, 132), (5, 24), (5, 34), (6, 65), (9, 68), (9, 258), (10, 17), (12, 257), (18, 129), (20, 33), (24, 34), (68, 258)] c34 w34 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X27

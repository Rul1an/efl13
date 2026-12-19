module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X27
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c55 (a : ℕ) : Shade :=
  if a == 104 then 7 else
  if a == 176 then 3 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 2 else
  if a == 392 then 1 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 6 else
  if a == 18 then 1 else
  if a == 20 then 7 else
  if a == 24 then 0 else
  if a == 33 then 5 else
  if a == 34 then 6 else
  if a == 65 then 4 else
  if a == 68 then 0 else
  if a == 129 then 2 else
  if a == 132 then 6 else
  if a == 257 then 7 else
  if a == 258 then 3 else
  0
def w55 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,6),(5,0),(6,3),(7,5),(8,4)} else
  if i = 1 then {(2,3),(4,5),(5,4),(6,1),(8,6)} else
  if i = 2 then {(1,5),(4,4),(5,2),(7,7),(8,0)} else
  if i = 3 then {(1,7),(3,2),(5,1),(7,0),(8,5)} else
  ∅
theorem ok55 : OK [104, 176, 194, 292, 336, 392] [(3, 24), (3, 68), (5, 18), (6, 129), (9, 258), (10, 65), (12, 33), (17, 34), (17, 132), (20, 257), (24, 68), (34, 132)] c55 w55 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c56 (a : ℕ) : Shade :=
  if a == 104 then 0 else
  if a == 176 then 2 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 1 else
  if a == 392 then 6 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 2 else
  if a == 10 then 1 else
  if a == 12 then 3 else
  if a == 17 then 3 else
  if a == 18 then 4 else
  if a == 20 then 0 else
  if a == 24 then 5 else
  if a == 33 then 6 else
  if a == 34 then 5 else
  if a == 65 then 4 else
  if a == 68 then 7 else
  if a == 129 then 5 else
  if a == 132 then 4 else
  if a == 257 then 7 else
  if a == 258 then 3 else
  0
def w56 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,6),(4,7),(6,2),(7,0),(8,5)} else
  if i = 1 then {(3,4),(5,3),(6,5),(7,7),(8,2)} else
  if i = 2 then {(3,7),(5,1),(6,6),(7,3),(8,4)} else
  if i = 3 then {(4,6),(5,7),(6,3),(7,1),(8,0)} else
  ∅
theorem ok56 : OK [104, 176, 194, 292, 336, 392] [(3, 20), (5, 10), (6, 9), (12, 17), (12, 258), (17, 258), (18, 65), (18, 132), (24, 34), (24, 129), (34, 129), (65, 132), (68, 257)] c56 w56 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c57 (a : ℕ) : Shade :=
  if a == 104 then 2 else
  if a == 176 then 1 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 3 else
  if a == 392 then 7 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 1 else
  if a == 12 then 4 else
  if a == 17 then 5 else
  if a == 18 then 4 else
  if a == 20 then 6 else
  if a == 24 then 0 else
  if a == 33 then 7 else
  if a == 34 then 3 else
  if a == 65 then 4 else
  if a == 68 then 7 else
  if a == 129 then 6 else
  if a == 132 then 5 else
  if a == 257 then 2 else
  if a == 258 then 5 else
  0
def w57 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,3),(3,5),(5,6),(6,1),(8,0)} else
  if i = 1 then {(4,2),(5,5),(6,0),(7,3),(8,6)} else
  if i = 2 then {(1,7),(5,0),(6,6),(7,2),(8,4)} else
  if i = 3 then {(3,6),(4,7),(6,5),(7,4),(8,1)} else
  ∅
theorem ok57 : OK [104, 176, 194, 292, 336, 392] [(3, 24), (5, 10), (6, 257), (9, 34), (12, 18), (12, 65), (17, 132), (17, 258), (18, 65), (20, 129), (33, 68), (132, 258)] c57 w57 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c58 (a : ℕ) : Shade :=
  if a == 104 then 6 else
  if a == 176 then 1 else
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
  if a == 20 then 3 else
  if a == 24 then 7 else
  if a == 33 then 2 else
  if a == 34 then 3 else
  if a == 65 then 5 else
  if a == 68 then 7 else
  if a == 129 then 7 else
  if a == 132 then 0 else
  if a == 257 then 6 else
  if a == 258 then 5 else
  0
def w58 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,1),(5,0),(6,3),(7,5),(8,4)} else
  if i = 1 then {(2,6),(4,5),(5,7),(7,4),(8,1)} else
  if i = 2 then {(4,2),(5,4),(6,1),(7,3),(8,7)} else
  if i = 3 then {(3,0),(5,5),(6,4),(7,6),(8,3)} else
  ∅
theorem ok58 : OK [104, 176, 194, 292, 336, 392] [(3, 132), (6, 33), (9, 20), (9, 34), (10, 17), (12, 65), (12, 258), (18, 257), (20, 34), (24, 68), (24, 129), (65, 258), (68, 129)] c58 w58 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c59 (a : ℕ) : Shade :=
  if a == 104 then 1 else
  if a == 176 then 0 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 7 else
  if a == 392 then 4 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 2 else
  if a == 10 then 3 else
  if a == 12 then 0 else
  if a == 17 then 4 else
  if a == 18 then 1 else
  if a == 20 then 5 else
  if a == 24 then 6 else
  if a == 33 then 6 else
  if a == 34 then 7 else
  if a == 65 then 3 else
  if a == 68 then 4 else
  if a == 129 then 7 else
  if a == 132 then 3 else
  if a == 257 then 5 else
  if a == 258 then 6 else
  0
def w59 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,4),(4,3),(6,5),(7,2),(8,0)} else
  if i = 1 then {(2,7),(3,5),(5,2),(7,6),(8,1)} else
  if i = 2 then {(4,2),(5,4),(6,0),(7,1),(8,3)} else
  if i = 3 then {(3,7),(5,3),(6,6),(7,5),(8,2)} else
  ∅
theorem ok59 : OK [104, 176, 194, 292, 336, 392] [(3, 12), (5, 18), (6, 9), (10, 65), (10, 132), (17, 68), (20, 257), (24, 33), (24, 258), (33, 258), (34, 129), (65, 132)] c59 w59 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X27

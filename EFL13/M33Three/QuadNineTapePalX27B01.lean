module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X27
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c5 (a : ℕ) : Shade :=
  if a == 104 then 2 else
  if a == 176 then 1 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 3 else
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
  if a == 24 then 7 else
  if a == 33 then 4 else
  if a == 34 then 3 else
  if a == 65 then 5 else
  if a == 68 then 7 else
  if a == 129 then 7 else
  if a == 132 then 6 else
  if a == 257 then 2 else
  if a == 258 then 1 else
  0
def w5 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,6),(4,2),(5,0),(6,1),(7,4)} else
  if i = 1 then {(1,7),(3,6),(6,0),(7,3),(8,5)} else
  if i = 2 then {(2,3),(4,4),(5,5),(7,2),(8,7)} else
  if i = 3 then {(3,1),(5,7),(6,4),(7,5),(8,6)} else
  ∅
theorem ok5 : OK [104, 176, 194, 292, 336, 392] [(3, 20), (5, 258), (6, 257), (9, 34), (10, 33), (12, 18), (12, 65), (17, 132), (18, 65), (24, 68), (24, 129), (68, 129)] c5 w5 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c6 (a : ℕ) : Shade :=
  if a == 104 then 1 else
  if a == 176 then 3 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 0 else
  if a == 392 then 7 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 5 else
  if a == 18 then 1 else
  if a == 20 then 6 else
  if a == 24 then 2 else
  if a == 33 then 4 else
  if a == 34 then 6 else
  if a == 65 then 7 else
  if a == 68 then 4 else
  if a == 129 then 2 else
  if a == 132 then 0 else
  if a == 257 then 6 else
  if a == 258 then 5 else
  0
def w6 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,7),(5,0),(6,6),(7,1),(8,4)} else
  if i = 1 then {(2,7),(5,2),(6,5),(7,6),(8,3)} else
  if i = 2 then {(3,0),(5,5),(6,2),(7,4),(8,1)} else
  if i = 3 then {(3,6),(4,4),(5,7),(6,3),(7,5)} else
  ∅
theorem ok6 : OK [104, 176, 194, 292, 336, 392] [(3, 132), (5, 18), (6, 24), (6, 129), (10, 33), (10, 68), (12, 17), (12, 258), (17, 258), (20, 34), (20, 257), (24, 129), (33, 68), (34, 257)] c6 w6 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c7 (a : ℕ) : Shade :=
  if a == 104 then 7 else
  if a == 176 then 0 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 1 else
  if a == 392 then 6 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 4 else
  if a == 18 then 6 else
  if a == 20 then 3 else
  if a == 24 then 2 else
  if a == 33 then 6 else
  if a == 34 then 1 else
  if a == 65 then 2 else
  if a == 68 then 0 else
  if a == 129 then 5 else
  if a == 132 then 4 else
  if a == 257 then 7 else
  if a == 258 then 3 else
  0
def w7 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,1),(5,4),(6,3),(7,2),(8,5)} else
  if i = 1 then {(1,7),(4,5),(5,2),(6,4),(8,0)} else
  if i = 2 then {(4,7),(5,5),(6,6),(7,1),(8,4)} else
  if i = 3 then {(3,0),(5,3),(6,5),(7,7),(8,2)} else
  ∅
theorem ok7 : OK [104, 176, 194, 292, 336, 392] [(3, 68), (5, 34), (6, 24), (6, 65), (9, 20), (9, 258), (10, 17), (10, 132), (12, 129), (17, 132), (18, 33), (20, 258), (24, 65)] c7 w7 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c8 (a : ℕ) : Shade :=
  if a == 104 then 1 else
  if a == 176 then 4 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 7 else
  if a == 392 then 6 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 2 else
  if a == 18 then 3 else
  if a == 20 then 6 else
  if a == 24 then 0 else
  if a == 33 then 6 else
  if a == 34 then 5 else
  if a == 65 then 5 else
  if a == 68 then 3 else
  if a == 129 then 7 else
  if a == 132 then 0 else
  if a == 257 then 4 else
  if a == 258 then 1 else
  0
def w8 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,5),(5,2),(6,4),(7,3),(8,0)} else
  if i = 1 then {(2,4),(4,1),(5,7),(6,2),(8,5)} else
  if i = 2 then {(1,6),(3,7),(6,0),(7,2),(8,3)} else
  if i = 3 then {(1,7),(3,2),(5,0),(6,6),(7,1)} else
  ∅
theorem ok8 : OK [104, 176, 194, 292, 336, 392] [(3, 24), (3, 132), (5, 258), (6, 17), (9, 18), (9, 68), (10, 257), (12, 34), (12, 65), (18, 68), (20, 33), (24, 132), (34, 65)] c8 w8 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c9 (a : ℕ) : Shade :=
  if a == 104 then 2 else
  if a == 176 then 1 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 7 else
  if a == 392 then 5 else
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
  if a == 34 then 5 else
  if a == 65 then 6 else
  if a == 68 then 3 else
  if a == 129 then 4 else
  if a == 132 then 0 else
  if a == 257 then 2 else
  if a == 258 then 6 else
  0
def w9 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,6),(4,3),(5,4),(6,5),(8,1)} else
  if i = 1 then {(1,7),(4,2),(5,6),(6,0),(7,3)} else
  if i = 2 then {(1,3),(5,0),(6,1),(7,7),(8,4)} else
  if i = 3 then {(3,7),(5,3),(6,4),(7,2),(8,0)} else
  ∅
theorem ok9 : OK [104, 176, 194, 292, 336, 392] [(3, 24), (3, 132), (5, 10), (6, 257), (9, 68), (12, 18), (12, 129), (17, 34), (18, 129), (20, 65), (20, 258), (24, 132), (65, 258)] c9 w9 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X27

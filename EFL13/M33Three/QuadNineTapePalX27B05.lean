module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X27
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c25 (a : ℕ) : Shade :=
  if a == 104 then 1 else
  if a == 176 then 5 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 7 else
  if a == 392 then 2 else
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
  if a == 34 then 7 else
  if a == 65 then 4 else
  if a == 68 then 0 else
  if a == 129 then 7 else
  if a == 132 then 4 else
  if a == 257 then 5 else
  if a == 258 then 1 else
  0
def w25 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,4),(5,3),(6,5),(7,1),(8,6)} else
  if i = 1 then {(4,1),(5,4),(6,3),(7,6),(8,0)} else
  if i = 2 then {(3,7),(5,0),(6,2),(7,3),(8,4)} else
  if i = 3 then {(2,7),(3,6),(5,2),(7,0),(8,3)} else
  ∅
theorem ok25 : OK [104, 176, 194, 292, 336, 392] [(3, 24), (3, 68), (5, 258), (6, 17), (9, 18), (10, 65), (10, 132), (12, 257), (20, 33), (24, 68), (34, 129), (65, 132)] c25 w25 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c26 (a : ℕ) : Shade :=
  if a == 104 then 1 else
  if a == 176 then 7 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 4 else
  if a == 392 then 2 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 5 else
  if a == 18 then 6 else
  if a == 20 then 3 else
  if a == 24 then 0 else
  if a == 33 then 6 else
  if a == 34 then 5 else
  if a == 65 then 2 else
  if a == 68 then 7 else
  if a == 129 then 4 else
  if a == 132 then 0 else
  if a == 257 then 7 else
  if a == 258 then 1 else
  0
def w26 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,7),(5,2),(6,0),(7,3),(8,6)} else
  if i = 1 then {(3,7),(5,0),(6,6),(7,5),(8,3)} else
  if i = 2 then {(4,1),(5,4),(6,3),(7,6),(8,0)} else
  if i = 3 then {(3,6),(4,2),(5,3),(6,5),(7,1)} else
  ∅
theorem ok26 : OK [104, 176, 194, 292, 336, 392] [(3, 24), (3, 132), (5, 258), (6, 65), (9, 20), (10, 129), (12, 17), (12, 34), (17, 34), (18, 33), (24, 132), (68, 257)] c26 w26 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c27 (a : ℕ) : Shade :=
  if a == 104 then 1 else
  if a == 176 then 0 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 3 else
  if a == 392 then 2 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 2 else
  if a == 18 then 5 else
  if a == 20 then 6 else
  if a == 24 then 7 else
  if a == 33 then 7 else
  if a == 34 then 3 else
  if a == 65 then 5 else
  if a == 68 then 4 else
  if a == 129 then 4 else
  if a == 132 then 3 else
  if a == 257 then 6 else
  if a == 258 then 1 else
  0
def w27 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,7),(2,0),(5,6),(7,5),(8,4)} else
  if i = 1 then {(3,0),(5,4),(6,2),(7,7),(8,5)} else
  if i = 2 then {(4,4),(5,2),(6,0),(7,6),(8,7)} else
  if i = 3 then {(3,6),(5,5),(6,7),(7,1),(8,0)} else
  ∅
theorem ok27 : OK [104, 176, 194, 292, 336, 392] [(5, 258), (6, 17), (9, 34), (9, 132), (10, 68), (10, 129), (12, 18), (12, 65), (18, 65), (20, 257), (24, 33), (34, 132), (68, 129)] c27 w27 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c28 (a : ℕ) : Shade :=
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
  if a == 18 then 6 else
  if a == 20 then 4 else
  if a == 24 then 1 else
  if a == 33 then 7 else
  if a == 34 then 1 else
  if a == 65 then 6 else
  if a == 68 then 7 else
  if a == 129 then 4 else
  if a == 132 then 0 else
  if a == 257 then 5 else
  if a == 258 then 3 else
  0
def w28 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,3),(5,6),(6,5),(7,7),(8,4)} else
  if i = 1 then {(2,6),(5,4),(6,3),(7,2),(8,1)} else
  if i = 2 then {(3,0),(5,3),(6,4),(7,1),(8,7)} else
  if i = 3 then {(3,7),(5,0),(6,1),(7,3),(8,2)} else
  ∅
theorem ok28 : OK [104, 176, 194, 292, 336, 392] [(3, 132), (5, 24), (5, 34), (6, 17), (9, 258), (10, 20), (10, 129), (12, 257), (18, 65), (20, 129), (24, 34), (33, 68)] c28 w28 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c29 (a : ℕ) : Shade :=
  if a == 104 then 0 else
  if a == 176 then 2 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 4 else
  if a == 392 then 1 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 5 else
  if a == 18 then 1 else
  if a == 20 then 6 else
  if a == 24 then 7 else
  if a == 33 then 6 else
  if a == 34 then 3 else
  if a == 65 then 7 else
  if a == 68 then 3 else
  if a == 129 then 4 else
  if a == 132 then 0 else
  if a == 257 then 2 else
  if a == 258 then 5 else
  0
def w29 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,3),(5,4),(6,5),(7,7),(8,6)} else
  if i = 1 then {(1,7),(3,6),(6,1),(7,3),(8,0)} else
  if i = 2 then {(1,6),(4,0),(5,7),(6,2),(7,5)} else
  if i = 3 then {(2,4),(3,2),(5,1),(7,6),(8,3)} else
  ∅
theorem ok29 : OK [104, 176, 194, 292, 336, 392] [(3, 132), (5, 18), (6, 257), (9, 34), (9, 68), (10, 129), (12, 17), (12, 258), (17, 258), (20, 33), (24, 65), (34, 68)] c29 w29 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X27

module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X27
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c0 (a : ℕ) : Shade :=
  if a == 104 then 0 else
  if a == 176 then 6 else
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
  if a == 17 then 4 else
  if a == 18 then 5 else
  if a == 20 then 0 else
  if a == 24 then 1 else
  if a == 33 then 2 else
  if a == 34 then 1 else
  if a == 65 then 6 else
  if a == 68 then 7 else
  if a == 129 then 7 else
  if a == 132 then 4 else
  if a == 257 then 5 else
  if a == 258 then 6 else
  0
def w0 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,6),(4,7),(5,3),(7,5),(8,1)} else
  if i = 1 then {(1,3),(5,4),(6,5),(7,0),(8,7)} else
  if i = 2 then {(3,6),(5,5),(6,2),(7,1),(8,4)} else
  if i = 3 then {(3,7),(4,2),(6,4),(7,3),(8,0)} else
  ∅
theorem ok0 : OK [104, 176, 194, 292, 336, 392] [(3, 20), (5, 24), (5, 34), (6, 33), (10, 17), (10, 132), (12, 18), (12, 257), (17, 132), (18, 257), (24, 34), (65, 258), (68, 129)] c0 w0 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c1 (a : ℕ) : Shade :=
  if a == 104 then 1 else
  if a == 176 then 0 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 5 else
  if a == 392 then 6 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 6 else
  if a == 18 then 7 else
  if a == 20 then 4 else
  if a == 24 then 2 else
  if a == 33 then 7 else
  if a == 34 then 6 else
  if a == 65 then 2 else
  if a == 68 then 7 else
  if a == 129 then 5 else
  if a == 132 then 3 else
  if a == 257 then 4 else
  if a == 258 then 1 else
  0
def w1 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,7),(5,2),(6,0),(7,1),(8,3)} else
  if i = 1 then {(2,0),(4,1),(5,5),(6,3),(8,2)} else
  if i = 2 then {(1,5),(5,3),(6,4),(7,7),(8,0)} else
  if i = 3 then {(1,3),(3,0),(6,6),(7,2),(8,7)} else
  ∅
theorem ok1 : OK [104, 176, 194, 292, 336, 392] [(5, 258), (6, 24), (6, 65), (9, 132), (10, 20), (10, 257), (12, 129), (17, 34), (18, 33), (18, 68), (20, 257), (24, 65), (33, 68)] c1 w1 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c2 (a : ℕ) : Shade :=
  if a == 104 then 7 else
  if a == 176 then 0 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 3 else
  if a == 392 then 1 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 5 else
  if a == 18 then 1 else
  if a == 20 then 4 else
  if a == 24 then 6 else
  if a == 33 then 2 else
  if a == 34 then 5 else
  if a == 65 then 6 else
  if a == 68 then 0 else
  if a == 129 then 7 else
  if a == 132 then 3 else
  if a == 257 then 4 else
  if a == 258 then 7 else
  0
def w2 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,7),(5,4),(6,5),(7,2),(8,6)} else
  if i = 1 then {(3,0),(4,2),(5,1),(6,4),(7,5)} else
  if i = 2 then {(1,3),(3,2),(6,1),(7,6),(8,0)} else
  if i = 3 then {(4,7),(5,3),(6,2),(7,4),(8,5)} else
  ∅
theorem ok2 : OK [104, 176, 194, 292, 336, 392] [(3, 68), (5, 18), (6, 33), (9, 132), (10, 20), (10, 257), (12, 17), (12, 34), (17, 34), (20, 257), (24, 65), (129, 258)] c2 w2 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c3 (a : ℕ) : Shade :=
  if a == 104 then 2 else
  if a == 176 then 0 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 6 else
  if a == 392 then 7 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 0 else
  if a == 17 then 2 else
  if a == 18 then 3 else
  if a == 20 then 5 else
  if a == 24 then 1 else
  if a == 33 then 5 else
  if a == 34 then 6 else
  if a == 65 then 7 else
  if a == 68 then 3 else
  if a == 129 then 6 else
  if a == 132 then 4 else
  if a == 257 then 4 else
  if a == 258 then 5 else
  0
def w3 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,7),(3,5),(5,1),(6,4),(8,2)} else
  if i = 1 then {(1,1),(5,4),(6,0),(7,2),(8,3)} else
  if i = 2 then {(2,6),(4,7),(5,3),(7,1),(8,0)} else
  if i = 3 then {(3,6),(5,7),(6,5),(7,3),(8,1)} else
  ∅
theorem ok3 : OK [104, 176, 194, 292, 336, 392] [(3, 12), (5, 24), (6, 17), (9, 18), (9, 68), (10, 132), (10, 257), (18, 68), (20, 33), (20, 258), (33, 258), (34, 129), (132, 257)] c3 w3 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c4 (a : ℕ) : Shade :=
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
  if a == 10 then 3 else
  if a == 12 then 4 else
  if a == 17 then 3 else
  if a == 18 then 5 else
  if a == 20 then 6 else
  if a == 24 then 7 else
  if a == 33 then 7 else
  if a == 34 then 1 else
  if a == 65 then 6 else
  if a == 68 then 3 else
  if a == 129 then 4 else
  if a == 132 then 0 else
  if a == 257 then 5 else
  if a == 258 then 4 else
  0
def w4 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,0),(5,3),(6,4),(7,5),(8,7)} else
  if i = 1 then {(2,7),(4,4),(5,5),(7,3),(8,2)} else
  if i = 2 then {(3,1),(5,4),(6,5),(7,7),(8,0)} else
  if i = 3 then {(3,5),(5,6),(6,7),(7,1),(8,3)} else
  ∅
theorem ok4 : OK [104, 176, 194, 292, 336, 392] [(3, 132), (5, 34), (6, 9), (10, 17), (10, 68), (12, 129), (12, 258), (17, 68), (18, 257), (20, 65), (24, 33), (129, 258)] c4 w4 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X27

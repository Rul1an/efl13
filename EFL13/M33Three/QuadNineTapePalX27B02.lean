module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X27
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c10 (a : ℕ) : Shade :=
  if a == 104 then 6 else
  if a == 176 then 1 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 2 else
  if a == 392 then 0 else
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
  if a == 34 then 4 else
  if a == 65 then 5 else
  if a == 68 then 0 else
  if a == 129 then 6 else
  if a == 132 then 3 else
  if a == 257 then 4 else
  if a == 258 then 1 else
  0
def w10 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,4),(5,2),(6,1),(7,5),(8,7)} else
  if i = 1 then {(3,1),(5,5),(6,7),(7,4),(8,3)} else
  if i = 2 then {(1,7),(5,0),(6,3),(7,2),(8,5)} else
  if i = 3 then {(3,5),(4,0),(5,3),(6,4),(8,6)} else
  ∅
theorem ok10 : OK [104, 176, 194, 292, 336, 392] [(3, 68), (5, 258), (6, 9), (10, 17), (10, 132), (12, 34), (12, 257), (17, 132), (18, 65), (20, 129), (24, 33), (34, 257)] c10 w10 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c11 (a : ℕ) : Shade :=
  if a == 104 then 2 else
  if a == 176 then 0 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 3 else
  if a == 392 then 5 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 0 else
  if a == 17 then 4 else
  if a == 18 then 5 else
  if a == 20 then 6 else
  if a == 24 then 1 else
  if a == 33 then 6 else
  if a == 34 then 7 else
  if a == 65 then 5 else
  if a == 68 then 4 else
  if a == 129 then 7 else
  if a == 132 then 3 else
  if a == 257 then 2 else
  if a == 258 then 1 else
  0
def w11 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,6),(5,3),(6,7),(7,1),(8,0)} else
  if i = 1 then {(1,3),(4,7),(6,0),(7,6),(8,4)} else
  if i = 2 then {(2,5),(4,2),(5,1),(7,4),(8,7)} else
  if i = 3 then {(3,7),(5,4),(6,1),(7,2),(8,6)} else
  ∅
theorem ok11 : OK [104, 176, 194, 292, 336, 392] [(3, 12), (5, 24), (5, 258), (6, 257), (9, 132), (10, 17), (10, 68), (17, 68), (18, 65), (20, 33), (24, 258), (34, 129)] c11 w11 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c12 (a : ℕ) : Shade :=
  if a == 104 then 6 else
  if a == 176 then 3 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 2 else
  if a == 392 then 0 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 2 else
  if a == 10 then 3 else
  if a == 12 then 4 else
  if a == 17 then 4 else
  if a == 18 then 5 else
  if a == 20 then 6 else
  if a == 24 then 1 else
  if a == 33 then 5 else
  if a == 34 then 7 else
  if a == 65 then 3 else
  if a == 68 then 0 else
  if a == 129 then 6 else
  if a == 132 then 5 else
  if a == 257 then 7 else
  if a == 258 then 4 else
  0
def w12 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,5),(5,0),(6,7),(7,4),(8,1)} else
  if i = 1 then {(2,3),(4,7),(5,1),(6,4),(8,5)} else
  if i = 2 then {(1,1),(3,7),(6,5),(7,2),(8,6)} else
  if i = 3 then {(1,6),(4,0),(5,2),(7,1),(8,3)} else
  ∅
theorem ok12 : OK [104, 176, 194, 292, 336, 392] [(3, 68), (5, 24), (6, 9), (10, 65), (12, 17), (12, 258), (17, 258), (18, 33), (18, 132), (20, 129), (33, 132), (34, 257)] c12 w12 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c13 (a : ℕ) : Shade :=
  if a == 104 then 2 else
  if a == 176 then 4 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 0 else
  if a == 392 then 5 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 0 else
  if a == 17 then 2 else
  if a == 18 then 1 else
  if a == 20 then 5 else
  if a == 24 then 6 else
  if a == 33 then 6 else
  if a == 34 then 7 else
  if a == 65 then 5 else
  if a == 68 then 7 else
  if a == 129 then 7 else
  if a == 132 then 3 else
  if a == 257 then 4 else
  if a == 258 then 3 else
  0
def w13 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,5),(3,1),(5,3),(6,6),(7,2)} else
  if i = 1 then {(4,3),(5,5),(6,4),(7,1),(8,7)} else
  if i = 2 then {(3,7),(5,0),(6,3),(7,6),(8,1)} else
  if i = 3 then {(2,4),(4,7),(5,1),(7,0),(8,2)} else
  ∅
theorem ok13 : OK [104, 176, 194, 292, 336, 392] [(3, 12), (5, 18), (6, 17), (9, 132), (9, 258), (10, 257), (20, 65), (24, 33), (34, 68), (34, 129), (68, 129), (132, 258)] c13 w13 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c14 (a : ℕ) : Shade :=
  if a == 104 then 2 else
  if a == 176 then 0 else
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
  if a == 18 then 3 else
  if a == 20 then 7 else
  if a == 24 then 1 else
  if a == 33 then 4 else
  if a == 34 then 7 else
  if a == 65 then 7 else
  if a == 68 then 3 else
  if a == 129 then 2 else
  if a == 132 then 4 else
  if a == 257 then 5 else
  if a == 258 then 1 else
  0
def w14 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,7),(5,5),(6,0),(7,1),(8,2)} else
  if i = 1 then {(1,6),(3,0),(6,5),(7,7),(8,3)} else
  if i = 2 then {(2,0),(4,2),(5,6),(6,1),(7,5)} else
  if i = 3 then {(4,5),(5,1),(6,6),(7,3),(8,7)} else
  ∅
theorem ok14 : OK [104, 176, 194, 292, 336, 392] [(5, 24), (5, 258), (6, 129), (9, 18), (9, 68), (10, 33), (10, 132), (12, 257), (18, 68), (20, 34), (20, 65), (24, 258), (33, 132), (34, 65)] c14 w14 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X27

module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X27
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c40 (a : ℕ) : Shade :=
  if a == 104 then 7 else
  if a == 176 then 2 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 3 else
  if a == 392 then 6 else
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
  if a == 33 then 5 else
  if a == 34 then 4 else
  if a == 65 then 6 else
  if a == 68 then 5 else
  if a == 129 then 3 else
  if a == 132 then 7 else
  if a == 257 then 7 else
  if a == 258 then 1 else
  0
def w40 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,0),(5,6),(6,1),(7,5),(8,4)} else
  if i = 1 then {(2,3),(5,1),(6,2),(7,4),(8,0)} else
  if i = 2 then {(1,6),(4,7),(5,3),(6,0),(7,1)} else
  if i = 3 then {(3,5),(4,6),(6,4),(7,0),(8,2)} else
  ∅
theorem ok40 : OK [104, 176, 194, 292, 336, 392] [(3, 20), (5, 24), (5, 258), (6, 9), (10, 129), (12, 17), (12, 34), (17, 34), (18, 33), (18, 68), (24, 258), (33, 68), (132, 257)] c40 w40 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c41 (a : ℕ) : Shade :=
  if a == 104 then 5 else
  if a == 176 then 7 else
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
  if a == 17 then 2 else
  if a == 18 then 3 else
  if a == 20 then 5 else
  if a == 24 then 6 else
  if a == 33 then 4 else
  if a == 34 then 6 else
  if a == 65 then 6 else
  if a == 68 then 0 else
  if a == 129 then 5 else
  if a == 132 then 3 else
  if a == 257 then 7 else
  if a == 258 then 4 else
  0
def w41 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,5),(5,0),(6,2),(7,1),(8,3)} else
  if i = 1 then {(2,7),(5,1),(6,4),(7,2),(8,6)} else
  if i = 2 then {(3,2),(4,0),(5,3),(6,7),(7,4)} else
  if i = 3 then {(2,6),(3,7),(5,2),(6,3),(8,5)} else
  ∅
theorem ok41 : OK [104, 176, 194, 292, 336, 392] [(3, 68), (5, 10), (6, 17), (9, 18), (9, 132), (12, 33), (12, 258), (18, 132), (20, 129), (24, 34), (24, 65), (33, 258), (34, 65)] c41 w41 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c42 (a : ℕ) : Shade :=
  if a == 104 then 5 else
  if a == 176 then 1 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 0 else
  if a == 392 then 6 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 0 else
  if a == 17 then 5 else
  if a == 18 then 6 else
  if a == 20 then 3 else
  if a == 24 then 2 else
  if a == 33 then 2 else
  if a == 34 then 7 else
  if a == 65 then 6 else
  if a == 68 then 4 else
  if a == 129 then 4 else
  if a == 132 then 7 else
  if a == 257 then 7 else
  if a == 258 then 1 else
  0
def w42 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,5),(2,6),(5,4),(7,0),(8,3)} else
  if i = 1 then {(4,4),(5,0),(6,7),(7,3),(8,2)} else
  if i = 2 then {(4,7),(5,3),(6,1),(7,2),(8,5)} else
  if i = 3 then {(3,7),(5,6),(6,3),(7,5),(8,4)} else
  ∅
theorem ok42 : OK [104, 176, 194, 292, 336, 392] [(3, 12), (5, 258), (6, 24), (6, 33), (9, 20), (10, 68), (10, 129), (18, 65), (24, 33), (34, 132), (34, 257), (68, 129), (132, 257)] c42 w42 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c43 (a : ℕ) : Shade :=
  if a == 104 then 5 else
  if a == 176 then 1 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 0 else
  if a == 392 then 4 else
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
  if a == 33 then 6 else
  if a == 34 then 7 else
  if a == 65 then 2 else
  if a == 68 then 3 else
  if a == 129 then 5 else
  if a == 132 then 7 else
  if a == 257 then 7 else
  if a == 258 then 3 else
  0
def w43 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,6),(5,0),(6,4),(7,2),(8,5)} else
  if i = 1 then {(1,4),(3,2),(5,3),(6,6),(7,0)} else
  if i = 2 then {(2,4),(3,6),(5,2),(6,7),(8,1)} else
  if i = 3 then {(2,5),(5,4),(6,1),(7,6),(8,2)} else
  ∅
theorem ok43 : OK [104, 176, 194, 292, 336, 392] [(3, 12), (5, 10), (6, 65), (9, 68), (9, 258), (18, 129), (20, 33), (24, 34), (24, 132), (24, 257), (34, 132), (34, 257), (68, 258), (132, 257)] c43 w43 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c44 (a : ℕ) : Shade :=
  if a == 104 then 0 else
  if a == 176 then 2 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 4 else
  if a == 392 then 7 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 5 else
  if a == 18 then 6 else
  if a == 20 then 7 else
  if a == 24 then 1 else
  if a == 33 then 7 else
  if a == 34 then 3 else
  if a == 65 then 2 else
  if a == 68 then 6 else
  if a == 129 then 4 else
  if a == 132 then 0 else
  if a == 257 then 6 else
  if a == 258 then 5 else
  0
def w44 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,3),(5,4),(6,7),(7,5),(8,1)} else
  if i = 1 then {(1,7),(3,2),(6,1),(7,6),(8,3)} else
  if i = 2 then {(3,6),(4,0),(5,5),(7,3),(8,2)} else
  if i = 3 then {(4,3),(5,6),(6,5),(7,1),(8,0)} else
  ∅
theorem ok44 : OK [104, 176, 194, 292, 336, 392] [(3, 132), (5, 24), (6, 65), (9, 34), (10, 129), (12, 17), (12, 258), (17, 258), (18, 68), (18, 257), (20, 33), (68, 257)] c44 w44 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X27

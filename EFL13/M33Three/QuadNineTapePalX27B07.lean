module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X27
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c35 (a : ℕ) : Shade :=
  if a == 104 then 2 else
  if a == 176 then 1 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 4 else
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
  if a == 33 then 6 else
  if a == 34 then 4 else
  if a == 65 then 7 else
  if a == 68 then 0 else
  if a == 129 then 4 else
  if a == 132 then 5 else
  if a == 257 then 2 else
  if a == 258 then 3 else
  0
def w35 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,5),(5,0),(6,3),(7,6),(8,7)} else
  if i = 1 then {(4,0),(5,3),(6,5),(7,2),(8,6)} else
  if i = 2 then {(3,6),(5,7),(6,1),(7,3),(8,5)} else
  if i = 3 then {(2,7),(4,2),(5,5),(6,6),(8,1)} else
  ∅
theorem ok35 : OK [104, 176, 194, 292, 336, 392] [(3, 68), (5, 10), (6, 257), (9, 20), (9, 258), (12, 34), (12, 129), (17, 132), (18, 33), (20, 258), (24, 65), (34, 129)] c35 w35 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c36 (a : ℕ) : Shade :=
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
  if a == 18 then 3 else
  if a == 20 then 6 else
  if a == 24 then 0 else
  if a == 33 then 2 else
  if a == 34 then 5 else
  if a == 65 then 6 else
  if a == 68 then 7 else
  if a == 129 then 4 else
  if a == 132 then 0 else
  if a == 257 then 7 else
  if a == 258 then 1 else
  0
def w36 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,4),(4,2),(6,3),(7,1),(8,5)} else
  if i = 1 then {(4,1),(5,6),(6,0),(7,5),(8,3)} else
  if i = 2 then {(2,3),(3,6),(5,4),(6,2),(8,0)} else
  if i = 3 then {(3,7),(5,0),(6,5),(7,3),(8,6)} else
  ∅
theorem ok36 : OK [104, 176, 194, 292, 336, 392] [(3, 24), (3, 132), (5, 258), (6, 33), (9, 18), (10, 129), (12, 17), (12, 34), (17, 34), (20, 65), (24, 132), (68, 257)] c36 w36 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c37 (a : ℕ) : Shade :=
  if a == 104 then 5 else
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
  if a == 17 then 4 else
  if a == 18 then 5 else
  if a == 20 then 6 else
  if a == 24 then 7 else
  if a == 33 then 7 else
  if a == 34 then 6 else
  if a == 65 then 3 else
  if a == 68 then 0 else
  if a == 129 then 6 else
  if a == 132 then 3 else
  if a == 257 then 5 else
  if a == 258 then 4 else
  0
def w37 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,1),(4,3),(5,0),(6,4),(7,7)} else
  if i = 1 then {(2,7),(4,0),(5,4),(7,2),(8,1)} else
  if i = 2 then {(2,5),(3,1),(5,2),(6,7),(8,6)} else
  if i = 3 then {(3,6),(5,3),(6,1),(7,5),(8,7)} else
  ∅
theorem ok37 : OK [104, 176, 194, 292, 336, 392] [(3, 68), (6, 9), (10, 65), (10, 132), (12, 17), (12, 258), (17, 258), (18, 257), (20, 34), (20, 129), (24, 33), (34, 129), (65, 132)] c37 w37 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c38 (a : ℕ) : Shade :=
  if a == 104 then 1 else
  if a == 176 then 5 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 2 else
  if a == 392 then 6 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 4 else
  if a == 18 then 6 else
  if a == 20 then 7 else
  if a == 24 then 0 else
  if a == 33 then 6 else
  if a == 34 then 7 else
  if a == 65 then 7 else
  if a == 68 then 3 else
  if a == 129 then 2 else
  if a == 132 then 4 else
  if a == 257 then 5 else
  if a == 258 then 1 else
  0
def w38 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,7),(5,3),(6,0),(7,1),(8,4)} else
  if i = 1 then {(1,5),(5,2),(6,6),(7,0),(8,3)} else
  if i = 2 then {(3,2),(5,0),(6,4),(7,3),(8,7)} else
  if i = 3 then {(2,6),(4,1),(5,4),(6,5),(8,0)} else
  ∅
theorem ok38 : OK [104, 176, 194, 292, 336, 392] [(3, 24), (5, 258), (6, 129), (9, 68), (10, 17), (10, 132), (12, 257), (17, 132), (18, 33), (20, 34), (20, 65), (34, 65)] c38 w38 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c39 (a : ℕ) : Shade :=
  if a == 104 then 5 else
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
  if a == 12 then 0 else
  if a == 17 then 2 else
  if a == 18 then 5 else
  if a == 20 then 4 else
  if a == 24 then 6 else
  if a == 33 then 6 else
  if a == 34 then 1 else
  if a == 65 then 7 else
  if a == 68 then 3 else
  if a == 129 then 5 else
  if a == 132 then 7 else
  if a == 257 then 4 else
  if a == 258 then 6 else
  0
def w39 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,5),(5,4),(6,2),(7,6),(8,1)} else
  if i = 1 then {(4,1),(5,2),(6,6),(7,4),(8,7)} else
  if i = 2 then {(1,3),(3,7),(6,1),(7,0),(8,5)} else
  if i = 3 then {(3,1),(4,7),(5,0),(6,4),(8,3)} else
  ∅
theorem ok39 : OK [104, 176, 194, 292, 336, 392] [(3, 12), (5, 34), (6, 17), (9, 68), (10, 20), (10, 257), (18, 129), (20, 257), (24, 33), (24, 258), (33, 258), (65, 132)] c39 w39 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X27

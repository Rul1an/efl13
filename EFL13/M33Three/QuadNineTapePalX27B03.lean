module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X27
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c15 (a : ℕ) : Shade :=
  if a == 104 then 0 else
  if a == 176 then 7 else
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
  if a == 18 then 3 else
  if a == 20 then 0 else
  if a == 24 then 1 else
  if a == 33 then 5 else
  if a == 34 then 6 else
  if a == 65 then 6 else
  if a == 68 then 7 else
  if a == 129 then 2 else
  if a == 132 then 3 else
  if a == 257 then 7 else
  if a == 258 then 1 else
  0
def w15 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,5),(5,2),(6,4),(7,0),(8,3)} else
  if i = 1 then {(3,2),(5,3),(6,1),(7,4),(8,5)} else
  if i = 2 then {(4,6),(5,1),(6,3),(7,5),(8,4)} else
  if i = 3 then {(3,7),(5,4),(6,5),(7,1),(8,0)} else
  ∅
theorem ok15 : OK [104, 176, 194, 292, 336, 392] [(3, 20), (5, 24), (5, 258), (6, 129), (9, 18), (9, 132), (10, 17), (12, 33), (18, 132), (24, 258), (34, 65), (68, 257)] c15 w15 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c16 (a : ℕ) : Shade :=
  if a == 104 then 5 else
  if a == 176 then 7 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 6 else
  if a == 392 then 2 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 1 else
  if a == 12 then 4 else
  if a == 17 then 2 else
  if a == 18 then 5 else
  if a == 20 then 3 else
  if a == 24 then 0 else
  if a == 33 then 6 else
  if a == 34 then 4 else
  if a == 65 then 4 else
  if a == 68 then 7 else
  if a == 129 then 5 else
  if a == 132 then 6 else
  if a == 257 then 7 else
  if a == 258 then 3 else
  0
def w16 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,5),(5,0),(6,3),(7,4),(8,1)} else
  if i = 1 then {(2,0),(3,6),(5,3),(6,1),(8,5)} else
  if i = 2 then {(3,7),(5,1),(6,2),(7,0),(8,4)} else
  if i = 3 then {(1,6),(4,1),(5,2),(6,0),(7,3)} else
  ∅
theorem ok16 : OK [104, 176, 194, 292, 336, 392] [(3, 24), (5, 10), (6, 17), (9, 20), (9, 258), (12, 34), (12, 65), (18, 129), (20, 258), (33, 132), (34, 65), (68, 257)] c16 w16 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c17 (a : ℕ) : Shade :=
  if a == 104 then 6 else
  if a == 176 then 5 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 7 else
  if a == 392 then 0 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 6 else
  if a == 18 then 3 else
  if a == 20 then 4 else
  if a == 24 then 2 else
  if a == 33 then 7 else
  if a == 34 then 1 else
  if a == 65 then 5 else
  if a == 68 then 0 else
  if a == 129 then 4 else
  if a == 132 then 7 else
  if a == 257 then 2 else
  if a == 258 then 6 else
  0
def w17 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,0),(5,4),(6,1),(7,6),(8,3)} else
  if i = 1 then {(3,7),(5,2),(6,3),(7,1),(8,5)} else
  if i = 2 then {(1,7),(5,0),(6,2),(7,3),(8,4)} else
  if i = 3 then {(2,6),(3,1),(5,3),(6,4),(7,2)} else
  ∅
theorem ok17 : OK [104, 176, 194, 292, 336, 392] [(3, 68), (5, 34), (6, 24), (6, 257), (9, 18), (10, 20), (10, 129), (12, 65), (17, 258), (20, 129), (24, 257), (33, 132)] c17 w17 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c18 (a : ℕ) : Shade :=
  if a == 104 then 0 else
  if a == 176 then 1 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 2 else
  if a == 392 then 4 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 2 else
  if a == 10 then 1 else
  if a == 12 then 3 else
  if a == 17 then 4 else
  if a == 18 then 5 else
  if a == 20 then 6 else
  if a == 24 then 7 else
  if a == 33 then 7 else
  if a == 34 then 3 else
  if a == 65 then 5 else
  if a == 68 then 4 else
  if a == 129 then 6 else
  if a == 132 then 0 else
  if a == 257 then 3 else
  if a == 258 then 7 else
  0
def w18 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,0),(5,4),(6,1),(7,7),(8,5)} else
  if i = 1 then {(3,6),(5,2),(6,3),(7,5),(8,0)} else
  if i = 2 then {(2,7),(5,5),(6,6),(7,3),(8,1)} else
  if i = 3 then {(1,4),(3,5),(5,6),(6,7),(7,2)} else
  ∅
theorem ok18 : OK [104, 176, 194, 292, 336, 392] [(3, 132), (5, 10), (6, 9), (12, 34), (12, 257), (17, 68), (18, 65), (20, 129), (24, 33), (24, 258), (33, 258), (34, 257)] c18 w18 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c19 (a : ℕ) : Shade :=
  if a == 104 then 7 else
  if a == 176 then 1 else
  if a == 194 then 8 else
  if a == 292 then 8 else
  if a == 336 then 0 else
  if a == 392 then 6 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 1 else
  if a == 12 then 4 else
  if a == 17 then 5 else
  if a == 18 then 4 else
  if a == 20 then 6 else
  if a == 24 then 2 else
  if a == 33 then 4 else
  if a == 34 then 3 else
  if a == 65 then 6 else
  if a == 68 then 3 else
  if a == 129 then 7 else
  if a == 132 then 0 else
  if a == 257 then 2 else
  if a == 258 then 5 else
  0
def w19 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,5),(5,0),(6,2),(7,4),(8,3)} else
  if i = 1 then {(2,7),(5,2),(6,4),(7,5),(8,1)} else
  if i = 2 then {(3,0),(4,3),(5,5),(6,1),(8,7)} else
  if i = 3 then {(4,7),(5,6),(6,5),(7,2),(8,4)} else
  ∅
theorem ok19 : OK [104, 176, 194, 292, 336, 392] [(3, 132), (5, 10), (6, 24), (6, 257), (9, 34), (9, 68), (12, 18), (12, 33), (17, 258), (18, 33), (20, 65), (24, 257), (34, 68)] c19 w19 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X27

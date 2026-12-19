module
public import EFL13.M33Three.QuadNineShortCheck
@[expose] public section
namespace EFL13M33Three.QuadNine.ShortPack.X25
open LL Finset Fork7
set_option maxHeartbeats 8400000
set_option maxRecDepth 8192
def c15 (a : ℕ) : Shade :=
  if a == 100 then 0 else
  if a == 168 then 8 else
  if a == 208 then 1 else
  if a == 304 then 7 else
  if a == 328 then 2 else
  if a == 388 then 6 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 1 else
  if a == 12 then 4 else
  if a == 17 then 2 else
  if a == 18 then 4 else
  if a == 20 then 3 else
  if a == 24 then 5 else
  if a == 33 then 6 else
  if a == 34 then 5 else
  if a == 65 then 7 else
  if a == 66 then 6 else
  if a == 129 then 4 else
  if a == 130 then 7 else
  if a == 257 then 5 else
  if a == 258 then 3 else
  0
def w15 : Fin 4 → Board := fun i =>
  if i = 0 then {(4,0),(5,4),(6,3),(7,5),(8,1)} else
  if i = 1 then {(2,7),(3,6),(5,3),(6,5),(7,0)} else
  if i = 2 then {(3,0),(4,6),(5,2),(7,3),(8,4)} else
  if i = 3 then {(2,5),(3,7),(5,1),(7,2),(8,0)} else
  ∅
theorem ok15 : OK [100, 168, 208, 304, 328, 388] [(5, 10), (6, 17), (9, 20), (9, 258), (12, 18), (12, 129), (18, 129), (20, 258), (24, 34), (24, 257), (33, 66), (34, 257), (65, 130)] c15 w15 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c16 (a : ℕ) : Shade :=
  if a == 100 then 8 else
  if a == 168 then 2 else
  if a == 208 then 0 else
  if a == 304 then 1 else
  if a == 328 then 5 else
  if a == 388 then 4 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 0 else
  if a == 17 then 2 else
  if a == 18 then 5 else
  if a == 20 then 6 else
  if a == 24 then 7 else
  if a == 33 then 7 else
  if a == 34 then 6 else
  if a == 65 then 4 else
  if a == 66 then 1 else
  if a == 129 then 5 else
  if a == 130 then 3 else
  if a == 257 then 6 else
  if a == 258 then 7 else
  0
def w16 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,7),(4,3),(5,5),(6,2),(8,0)} else
  if i = 1 then {(3,1),(5,3),(6,6),(7,7),(8,2)} else
  if i = 2 then {(2,5),(3,6),(5,4),(6,3),(7,1)} else
  if i = 3 then {(4,4),(5,0),(6,7),(7,6),(8,3)} else
  ∅
theorem ok16 : OK [100, 168, 208, 304, 328, 388] [(3, 12), (5, 66), (6, 17), (9, 130), (10, 65), (18, 129), (20, 34), (20, 257), (24, 33), (24, 258), (33, 258), (34, 257)] c16 w16 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c17 (a : ℕ) : Shade :=
  if a == 100 then 6 else
  if a == 168 then 0 else
  if a == 208 then 8 else
  if a == 304 then 2 else
  if a == 328 then 1 else
  if a == 388 then 3 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 5 else
  if a == 17 then 6 else
  if a == 18 then 1 else
  if a == 20 then 0 else
  if a == 24 then 7 else
  if a == 33 then 7 else
  if a == 34 then 3 else
  if a == 65 then 4 else
  if a == 66 then 5 else
  if a == 129 then 2 else
  if a == 130 then 6 else
  if a == 257 then 5 else
  if a == 258 then 7 else
  0
def w17 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,6),(4,3),(6,2),(7,5),(8,4)} else
  if i = 1 then {(3,2),(5,4),(6,7),(7,1),(8,0)} else
  if i = 2 then {(2,4),(4,5),(5,1),(6,3),(7,7)} else
  if i = 3 then {(2,7),(5,5),(6,0),(7,4),(8,6)} else
  ∅
theorem ok17 : OK [100, 168, 208, 304, 328, 388] [(3, 20), (5, 18), (6, 129), (9, 34), (10, 65), (12, 66), (12, 257), (17, 130), (24, 33), (24, 258), (33, 258), (66, 257)] c17 w17 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c18 (a : ℕ) : Shade :=
  if a == 100 then 4 else
  if a == 168 then 5 else
  if a == 208 then 0 else
  if a == 304 then 8 else
  if a == 328 then 1 else
  if a == 388 then 3 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 0 else
  if a == 17 then 5 else
  if a == 18 then 3 else
  if a == 20 then 6 else
  if a == 24 then 7 else
  if a == 33 then 7 else
  if a == 34 then 1 else
  if a == 65 then 6 else
  if a == 66 then 5 else
  if a == 129 then 4 else
  if a == 130 then 7 else
  if a == 257 then 2 else
  if a == 258 then 6 else
  0
def w18 : Fin 4 → Board := fun i =>
  if i = 0 then {(3,2),(4,4),(5,6),(7,1),(8,5)} else
  if i = 1 then {(2,5),(4,1),(5,0),(6,2),(8,7)} else
  if i = 2 then {(4,2),(5,3),(6,7),(7,6),(8,0)} else
  if i = 3 then {(2,7),(3,6),(5,2),(6,3),(8,4)} else
  ∅
theorem ok18 : OK [100, 168, 208, 304, 328, 388] [(3, 12), (5, 34), (6, 257), (9, 18), (10, 129), (17, 66), (20, 65), (20, 258), (24, 33), (24, 130), (33, 130), (65, 258)] c18 w18 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
def c19 (a : ℕ) : Shade :=
  if a == 100 then 7 else
  if a == 168 then 2 else
  if a == 208 then 8 else
  if a == 304 then 0 else
  if a == 328 then 6 else
  if a == 388 then 3 else
  if a == 3 then 0 else
  if a == 5 then 1 else
  if a == 6 then 2 else
  if a == 9 then 3 else
  if a == 10 then 4 else
  if a == 12 then 0 else
  if a == 17 then 2 else
  if a == 18 then 3 else
  if a == 20 then 4 else
  if a == 24 then 1 else
  if a == 33 then 5 else
  if a == 34 then 6 else
  if a == 65 then 4 else
  if a == 66 then 1 else
  if a == 129 then 6 else
  if a == 130 then 7 else
  if a == 257 then 7 else
  if a == 258 then 5 else
  0
def w19 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,5),(5,4),(6,3),(7,1),(8,2)} else
  if i = 1 then {(3,5),(5,3),(6,0),(7,4),(8,1)} else
  if i = 2 then {(3,7),(4,6),(6,2),(7,5),(8,4)} else
  if i = 3 then {(2,6),(4,7),(5,1),(6,5),(7,0)} else
  ∅
theorem ok19 : OK [100, 168, 208, 304, 328, 388] [(3, 12), (5, 24), (5, 66), (6, 17), (9, 18), (10, 20), (10, 65), (20, 65), (24, 66), (33, 258), (34, 129), (130, 257)] c19 w19 := by
  unfold OK
  simp only [← List.mem_toFinset]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
end EFL13M33Three.QuadNine.ShortPack.X25

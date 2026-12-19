module
public import EFL13.M33Three.QuadNineCheck7
public import EFL13.M33Three.QuadNinePoolFast
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork7.PoolY0802
open LL Finset
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
def roots : Rep := [11, 28, 104, 164, 208, 304, 322, 385]
def groups : List Fork := [(5, 18, 34), (6, 17, 33), (65, 136, 264), (130, 68, 260)]
def c0 (a : ℕ) : Shade :=
  if a == 11 then 6 else
  if a == 28 then 2 else
  if a == 104 then 0 else
  if a == 164 then 8 else
  if a == 208 then 7 else
  if a == 304 then 5 else
  if a == 322 then 8 else
  if a == 385 then 3 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 17 then 1 else
  if a == 18 then 0 else
  if a == 33 then 2 else
  if a == 34 then 3 else
  if a == 65 then 4 else
  if a == 68 then 5 else
  if a == 130 then 5 else
  if a == 136 then 4 else
  if a == 260 then 6 else
  if a == 264 then 7 else
  0
def w0 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,7),(3,3),(4,6),(5,4),(6,1),(7,0),(8,2)} else
  if i = 1 then {(0,7),(1,2),(2,4),(3,1),(5,6),(6,3),(8,0)} else
  if i = 2 then {(0,5),(1,7),(4,3),(5,1),(6,2),(7,6),(8,4)} else
  if i = 3 then {(1,4),(2,3),(3,5),(5,7),(6,6),(7,2),(8,1)} else
  ∅
theorem ok0 : OK roots [(5, 18), (6, 17), (65, 136), (130, 68)] c0 w0 := Fast.ok_fast (by decide +kernel)
def c1 (a : ℕ) : Shade :=
  if a == 11 then 5 else
  if a == 28 then 2 else
  if a == 104 then 6 else
  if a == 164 then 8 else
  if a == 208 then 7 else
  if a == 304 then 4 else
  if a == 322 then 8 else
  if a == 385 then 3 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 17 then 1 else
  if a == 18 then 0 else
  if a == 33 then 2 else
  if a == 34 then 3 else
  if a == 65 then 4 else
  if a == 68 then 5 else
  if a == 130 then 6 else
  if a == 136 then 4 else
  if a == 260 then 6 else
  if a == 264 then 7 else
  0
def w1 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,7),(3,3),(4,6),(5,0),(6,2),(7,5),(8,1)} else
  if i = 1 then {(0,6),(1,2),(3,0),(4,5),(5,7),(6,3),(7,1)} else
  if i = 2 then {(0,7),(1,4),(2,3),(5,5),(6,1),(7,0),(8,2)} else
  if i = 3 then {(1,7),(2,4),(3,1),(4,3),(6,0),(7,2),(8,5)} else
  ∅
theorem ok1 : OK roots [(5, 18), (6, 17), (65, 136), (130, 260)] c1 w1 := Fast.ok_fast (by decide +kernel)
def c2 (a : ℕ) : Shade :=
  if a == 11 then 8 else
  if a == 28 then 2 else
  if a == 104 then 0 else
  if a == 164 then 8 else
  if a == 208 then 7 else
  if a == 304 then 5 else
  if a == 322 then 6 else
  if a == 385 then 3 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 17 then 1 else
  if a == 18 then 0 else
  if a == 33 then 2 else
  if a == 34 then 3 else
  if a == 65 then 4 else
  if a == 68 then 5 else
  if a == 130 then 5 else
  if a == 136 then 6 else
  if a == 260 then 7 else
  if a == 264 then 4 else
  0
def w2 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,2),(2,6),(3,3),(5,7),(6,1),(7,4),(8,0)} else
  if i = 1 then {(0,5),(2,3),(3,7),(4,4),(5,6),(6,2),(7,1)} else
  if i = 2 then {(0,6),(1,7),(2,4),(3,5),(4,3),(7,2),(8,1)} else
  if i = 3 then {(0,7),(1,4),(4,6),(5,1),(6,3),(7,0),(8,2)} else
  ∅
theorem ok2 : OK roots [(5, 18), (6, 17), (65, 264), (130, 68)] c2 w2 := Fast.ok_fast (by decide +kernel)
def c3 (a : ℕ) : Shade :=
  if a == 11 then 8 else
  if a == 28 then 2 else
  if a == 104 then 0 else
  if a == 164 then 4 else
  if a == 208 then 8 else
  if a == 304 then 5 else
  if a == 322 then 7 else
  if a == 385 then 3 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 17 then 1 else
  if a == 18 then 0 else
  if a == 33 then 2 else
  if a == 34 then 3 else
  if a == 65 then 4 else
  if a == 68 then 5 else
  if a == 130 then 6 else
  if a == 136 then 7 else
  if a == 260 then 6 else
  if a == 264 then 4 else
  0
def w3 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,5),(2,7),(3,3),(4,4),(5,6),(6,1),(7,2)} else
  if i = 1 then {(0,5),(1,2),(2,3),(3,1),(4,6),(5,7),(7,0)} else
  if i = 2 then {(0,7),(3,6),(4,3),(5,1),(6,2),(7,5),(8,0)} else
  if i = 3 then {(0,6),(1,4),(3,5),(4,7),(6,3),(7,1),(8,2)} else
  ∅
theorem ok3 : OK roots [(5, 18), (6, 17), (65, 264), (130, 260)] c3 w3 := Fast.ok_fast (by decide +kernel)
def c4 (a : ℕ) : Shade :=
  if a == 11 then 6 else
  if a == 28 then 8 else
  if a == 104 then 0 else
  if a == 164 then 2 else
  if a == 208 then 7 else
  if a == 304 then 4 else
  if a == 322 then 8 else
  if a == 385 then 3 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 17 then 2 else
  if a == 18 then 0 else
  if a == 33 then 1 else
  if a == 34 then 3 else
  if a == 65 then 4 else
  if a == 68 then 5 else
  if a == 130 then 5 else
  if a == 136 then 4 else
  if a == 260 then 6 else
  if a == 264 then 7 else
  0
def w4 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,5),(2,7),(3,1),(4,3),(5,6),(6,2),(7,0)} else
  if i = 1 then {(1,2),(3,3),(4,5),(5,7),(6,1),(7,6),(8,0)} else
  if i = 2 then {(0,7),(1,4),(2,3),(3,2),(4,1),(5,5),(6,6)} else
  if i = 3 then {(1,7),(2,4),(3,5),(4,6),(6,3),(7,1),(8,2)} else
  ∅
theorem ok4 : OK roots [(5, 18), (6, 33), (65, 136), (130, 68)] c4 w4 := Fast.ok_fast (by decide +kernel)
def c5 (a : ℕ) : Shade :=
  if a == 11 then 5 else
  if a == 28 then 8 else
  if a == 104 then 0 else
  if a == 164 then 2 else
  if a == 208 then 7 else
  if a == 304 then 4 else
  if a == 322 then 8 else
  if a == 385 then 3 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 17 then 2 else
  if a == 18 then 0 else
  if a == 33 then 1 else
  if a == 34 then 3 else
  if a == 65 then 4 else
  if a == 68 then 5 else
  if a == 130 then 6 else
  if a == 136 then 4 else
  if a == 260 then 6 else
  if a == 264 then 7 else
  0
def w5 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,6),(1,4),(2,3),(4,5),(5,7),(6,1),(8,2)} else
  if i = 1 then {(2,7),(3,3),(4,6),(5,5),(6,2),(7,0),(8,1)} else
  if i = 2 then {(1,7),(3,2),(4,1),(5,6),(6,3),(7,5),(8,0)} else
  if i = 3 then {(0,7),(1,2),(2,4),(3,1),(4,3),(6,6),(8,5)} else
  ∅
theorem ok5 : OK roots [(5, 18), (6, 33), (65, 136), (130, 260)] c5 w5 := Fast.ok_fast (by decide +kernel)
def c6 (a : ℕ) : Shade :=
  if a == 11 then 7 else
  if a == 28 then 3 else
  if a == 104 then 8 else
  if a == 164 then 2 else
  if a == 208 then 1 else
  if a == 304 then 5 else
  if a == 322 then 6 else
  if a == 385 then 8 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 17 then 2 else
  if a == 18 then 0 else
  if a == 33 then 1 else
  if a == 34 then 3 else
  if a == 65 then 4 else
  if a == 68 then 5 else
  if a == 130 then 5 else
  if a == 136 then 6 else
  if a == 260 then 7 else
  if a == 264 then 4 else
  0
def w6 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,6),(1,2),(4,4),(5,0),(6,7),(7,3),(8,1)} else
  if i = 1 then {(0,5),(2,6),(3,2),(4,7),(6,3),(7,4),(8,0)} else
  if i = 2 then {(0,3),(2,4),(3,5),(5,6),(6,0),(7,7),(8,2)} else
  if i = 3 then {(1,4),(3,1),(4,6),(5,7),(6,2),(7,0),(8,3)} else
  ∅
theorem ok6 : OK roots [(5, 18), (6, 33), (65, 264), (130, 68)] c6 w6 := Fast.ok_fast (by decide +kernel)
def c7 (a : ℕ) : Shade :=
  if a == 11 then 5 else
  if a == 28 then 8 else
  if a == 104 then 6 else
  if a == 164 then 2 else
  if a == 208 then 1 else
  if a == 304 then 7 else
  if a == 322 then 8 else
  if a == 385 then 3 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 17 then 2 else
  if a == 18 then 0 else
  if a == 33 then 1 else
  if a == 34 then 3 else
  if a == 65 then 4 else
  if a == 68 then 5 else
  if a == 130 then 6 else
  if a == 136 then 7 else
  if a == 260 then 6 else
  if a == 264 then 4 else
  0
def w7 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,6),(2,3),(3,2),(4,4),(6,7),(7,5),(8,0)} else
  if i = 1 then {(1,7),(2,4),(3,3),(4,5),(5,0),(6,2),(8,1)} else
  if i = 2 then {(0,7),(1,2),(3,1),(4,3),(5,4),(6,0),(8,5)} else
  if i = 3 then {(1,4),(2,7),(4,6),(5,5),(6,3),(7,0),(8,2)} else
  ∅
theorem ok7 : OK roots [(5, 18), (6, 33), (65, 264), (130, 260)] c7 w7 := Fast.ok_fast (by decide +kernel)
def c8 (a : ℕ) : Shade :=
  if a == 11 then 6 else
  if a == 28 then 8 else
  if a == 104 then 2 else
  if a == 164 then 7 else
  if a == 208 then 0 else
  if a == 304 then 4 else
  if a == 322 then 3 else
  if a == 385 then 8 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 17 then 1 else
  if a == 18 then 2 else
  if a == 33 then 3 else
  if a == 34 then 0 else
  if a == 65 then 4 else
  if a == 68 then 5 else
  if a == 130 then 5 else
  if a == 136 then 4 else
  if a == 260 then 6 else
  if a == 264 then 7 else
  0
def w8 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,5),(2,2),(3,3),(5,1),(6,7),(7,6),(8,0)} else
  if i = 1 then {(1,7),(2,4),(3,5),(4,3),(5,6),(6,1),(7,2)} else
  if i = 2 then {(0,7),(1,4),(3,1),(4,6),(5,5),(7,3),(8,2)} else
  if i = 3 then {(0,2),(2,3),(3,0),(4,7),(6,6),(7,1),(8,5)} else
  ∅
theorem ok8 : OK roots [(5, 34), (6, 17), (65, 136), (130, 68)] c8 w8 := Fast.ok_fast (by decide +kernel)
def c9 (a : ℕ) : Shade :=
  if a == 11 then 5 else
  if a == 28 then 8 else
  if a == 104 then 2 else
  if a == 164 then 7 else
  if a == 208 then 0 else
  if a == 304 then 4 else
  if a == 322 then 3 else
  if a == 385 then 8 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 17 then 1 else
  if a == 18 then 2 else
  if a == 33 then 3 else
  if a == 34 then 0 else
  if a == 65 then 4 else
  if a == 68 then 5 else
  if a == 130 then 6 else
  if a == 136 then 4 else
  if a == 260 then 6 else
  if a == 264 then 7 else
  0
def w9 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,4),(3,6),(4,3),(5,1),(6,7),(7,5),(8,2)} else
  if i = 1 then {(0,2),(1,7),(3,3),(4,5),(5,6),(6,1),(8,0)} else
  if i = 2 then {(0,6),(2,3),(3,0),(4,7),(5,5),(7,2),(8,1)} else
  if i = 3 then {(0,7),(1,4),(2,2),(3,1),(4,6),(7,3),(8,5)} else
  ∅
theorem ok9 : OK roots [(5, 34), (6, 17), (65, 136), (130, 260)] c9 w9 := Fast.ok_fast (by decide +kernel)
def c10 (a : ℕ) : Shade :=
  if a == 11 then 8 else
  if a == 28 then 3 else
  if a == 104 then 7 else
  if a == 164 then 4 else
  if a == 208 then 8 else
  if a == 304 then 5 else
  if a == 322 then 6 else
  if a == 385 then 2 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 17 then 1 else
  if a == 18 then 2 else
  if a == 33 then 3 else
  if a == 34 then 0 else
  if a == 65 then 4 else
  if a == 68 then 5 else
  if a == 130 then 5 else
  if a == 136 then 6 else
  if a == 260 then 7 else
  if a == 264 then 4 else
  0
def w10 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,7),(1,4),(3,2),(4,6),(6,0),(7,3),(8,1)} else
  if i = 1 then {(2,6),(3,1),(4,4),(5,2),(6,3),(7,7),(8,0)} else
  if i = 2 then {(0,6),(1,3),(3,5),(4,7),(5,1),(6,2),(7,0)} else
  if i = 3 then {(0,5),(1,7),(2,2),(4,0),(5,6),(7,1),(8,3)} else
  ∅
theorem ok10 : OK roots [(5, 34), (6, 17), (65, 264), (130, 68)] c10 w10 := Fast.ok_fast (by decide +kernel)
def c11 (a : ℕ) : Shade :=
  if a == 11 then 5 else
  if a == 28 then 8 else
  if a == 104 then 2 else
  if a == 164 then 4 else
  if a == 208 then 0 else
  if a == 304 then 7 else
  if a == 322 then 3 else
  if a == 385 then 8 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 17 then 1 else
  if a == 18 then 2 else
  if a == 33 then 3 else
  if a == 34 then 0 else
  if a == 65 then 4 else
  if a == 68 then 5 else
  if a == 130 then 6 else
  if a == 136 then 7 else
  if a == 260 then 6 else
  if a == 264 then 4 else
  0
def w11 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,7),(3,0),(4,5),(5,6),(6,1),(7,3),(8,2)} else
  if i = 1 then {(0,2),(1,7),(2,3),(3,1),(4,6),(7,5),(8,0)} else
  if i = 2 then {(0,6),(1,4),(4,3),(5,5),(6,7),(7,2),(8,1)} else
  if i = 3 then {(0,7),(2,2),(3,3),(4,4),(5,1),(6,6),(8,5)} else
  ∅
theorem ok11 : OK roots [(5, 34), (6, 17), (65, 264), (130, 260)] c11 w11 := Fast.ok_fast (by decide +kernel)
def c12 (a : ℕ) : Shade :=
  if a == 11 then 6 else
  if a == 28 then 8 else
  if a == 104 then 3 else
  if a == 164 then 7 else
  if a == 208 then 1 else
  if a == 304 then 4 else
  if a == 322 then 2 else
  if a == 385 then 8 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 17 then 2 else
  if a == 18 then 3 else
  if a == 33 then 1 else
  if a == 34 then 0 else
  if a == 65 then 4 else
  if a == 68 then 5 else
  if a == 130 then 5 else
  if a == 136 then 4 else
  if a == 260 then 6 else
  if a == 264 then 7 else
  0
def w12 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,3),(3,1),(4,5),(5,2),(6,7),(7,6),(8,0)} else
  if i = 1 then {(0,5),(1,7),(2,2),(4,0),(5,6),(7,3),(8,1)} else
  if i = 2 then {(0,7),(1,4),(3,0),(4,6),(5,5),(7,2),(8,3)} else
  if i = 3 then {(0,3),(2,4),(3,2),(4,7),(6,6),(7,0),(8,5)} else
  ∅
theorem ok12 : OK roots [(5, 34), (6, 33), (65, 136), (130, 68)] c12 w12 := Fast.ok_fast (by decide +kernel)
def c13 (a : ℕ) : Shade :=
  if a == 11 then 5 else
  if a == 28 then 8 else
  if a == 104 then 3 else
  if a == 164 then 7 else
  if a == 208 then 1 else
  if a == 304 then 4 else
  if a == 322 then 2 else
  if a == 385 then 8 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 17 then 2 else
  if a == 18 then 3 else
  if a == 33 then 1 else
  if a == 34 then 0 else
  if a == 65 then 4 else
  if a == 68 then 5 else
  if a == 130 then 6 else
  if a == 136 then 4 else
  if a == 260 then 6 else
  if a == 264 then 7 else
  0
def w13 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,3),(3,1),(4,6),(5,5),(6,7),(7,2),(8,0)} else
  if i = 1 then {(0,7),(2,3),(3,0),(4,5),(5,2),(6,6),(8,1)} else
  if i = 2 then {(1,7),(2,4),(3,2),(4,0),(5,6),(7,5),(8,3)} else
  if i = 3 then {(0,6),(1,4),(2,2),(4,7),(6,0),(7,3),(8,5)} else
  ∅
theorem ok13 : OK roots [(5, 34), (6, 33), (65, 136), (130, 260)] c13 w13 := Fast.ok_fast (by decide +kernel)
def c14 (a : ℕ) : Shade :=
  if a == 11 then 7 else
  if a == 28 then 8 else
  if a == 104 then 2 else
  if a == 164 then 3 else
  if a == 208 then 0 else
  if a == 304 then 5 else
  if a == 322 then 6 else
  if a == 385 then 8 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 17 then 2 else
  if a == 18 then 3 else
  if a == 33 then 1 else
  if a == 34 then 0 else
  if a == 65 then 4 else
  if a == 68 then 5 else
  if a == 130 then 5 else
  if a == 136 then 6 else
  if a == 260 then 7 else
  if a == 264 then 4 else
  0
def w14 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,3),(1,2),(2,4),(3,0),(4,1),(5,6),(6,7)} else
  if i = 1 then {(0,5),(1,4),(2,2),(3,1),(4,6),(7,7),(8,3)} else
  if i = 2 then {(0,6),(3,3),(4,4),(5,7),(6,1),(7,2),(8,0)} else
  if i = 3 then {(2,6),(3,5),(4,7),(5,4),(6,3),(7,1),(8,2)} else
  ∅
theorem ok14 : OK roots [(5, 34), (6, 33), (65, 264), (130, 68)] c14 w14 := Fast.ok_fast (by decide +kernel)
def c15 (a : ℕ) : Shade :=
  if a == 11 then 5 else
  if a == 28 then 8 else
  if a == 104 then 6 else
  if a == 164 then 3 else
  if a == 208 then 1 else
  if a == 304 then 7 else
  if a == 322 then 2 else
  if a == 385 then 8 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 17 then 2 else
  if a == 18 then 3 else
  if a == 33 then 1 else
  if a == 34 then 0 else
  if a == 65 then 4 else
  if a == 68 then 5 else
  if a == 130 then 6 else
  if a == 136 then 7 else
  if a == 260 then 6 else
  if a == 264 then 4 else
  0
def w15 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,7),(2,2),(3,1),(4,0),(5,5),(7,4),(8,3)} else
  if i = 1 then {(0,7),(2,4),(3,0),(4,6),(6,3),(7,2),(8,5)} else
  if i = 2 then {(0,6),(1,4),(3,3),(4,5),(5,2),(6,7),(7,0)} else
  if i = 3 then {(0,3),(2,7),(3,2),(4,4),(6,0),(7,5),(8,1)} else
  ∅
theorem ok15 : OK roots [(5, 34), (6, 33), (65, 264), (130, 260)] c15 w15 := Fast.ok_fast (by decide +kernel)
theorem solved : Universal roots := by
  apply universal (gs := groups) (by decide +kernel)
  intro B h
  rw [show paths groups = [[(5, 18), (6, 17), (65, 136), (130, 68)], [(5, 18), (6, 17), (65, 136), (130, 260)], [(5, 18), (6, 17), (65, 264), (130, 68)], [(5, 18), (6, 17), (65, 264), (130, 260)], [(5, 18), (6, 33), (65, 136), (130, 68)], [(5, 18), (6, 33), (65, 136), (130, 260)], [(5, 18), (6, 33), (65, 264), (130, 68)], [(5, 18), (6, 33), (65, 264), (130, 260)], [(5, 34), (6, 17), (65, 136), (130, 68)], [(5, 34), (6, 17), (65, 136), (130, 260)], [(5, 34), (6, 17), (65, 264), (130, 68)], [(5, 34), (6, 17), (65, 264), (130, 260)], [(5, 34), (6, 33), (65, 136), (130, 68)], [(5, 34), (6, 33), (65, 136), (130, 260)], [(5, 34), (6, 33), (65, 264), (130, 68)], [(5, 34), (6, 33), (65, 264), (130, 260)]] by decide +kernel] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,ok0⟩
  · exact ⟨_,_,ok1⟩
  · exact ⟨_,_,ok2⟩
  · exact ⟨_,_,ok3⟩
  · exact ⟨_,_,ok4⟩
  · exact ⟨_,_,ok5⟩
  · exact ⟨_,_,ok6⟩
  · exact ⟨_,_,ok7⟩
  · exact ⟨_,_,ok8⟩
  · exact ⟨_,_,ok9⟩
  · exact ⟨_,_,ok10⟩
  · exact ⟨_,_,ok11⟩
  · exact ⟨_,_,ok12⟩
  · exact ⟨_,_,ok13⟩
  · exact ⟨_,_,ok14⟩
  · exact ⟨_,_,ok15⟩
end EFL13M33Three.QuadNine.Fork7.PoolY0802

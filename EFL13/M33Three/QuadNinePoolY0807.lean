module
public import EFL13.M33Three.QuadNineCheck7
public import EFL13.M33Three.QuadNinePoolFast
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork7.PoolY0807
open LL Finset
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
def roots : Rep := [21, 112, 162, 200, 259, 296, 324, 400]
def groups : List Fork := [(6, 9, 24), (10, 33, 36), (65, 12, 132), (129, 18, 66)]
def c0 (a : ℕ) : Shade :=
  if a == 21 then 6 else
  if a == 112 then 8 else
  if a == 162 then 4 else
  if a == 200 then 5 else
  if a == 259 then 8 else
  if a == 296 then 7 else
  if a == 324 then 3 else
  if a == 400 then 0 else
  if a == 6 then 0 else
  if a == 9 then 0 else
  if a == 10 then 1 else
  if a == 12 then 2 else
  if a == 18 then 3 else
  if a == 24 then 4 else
  if a == 33 then 1 else
  if a == 36 then 5 else
  if a == 65 then 2 else
  if a == 66 then 6 else
  if a == 129 then 3 else
  if a == 132 then 7 else
  0
def w0 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,4),(3,6),(4,1),(5,3),(6,7),(7,2),(8,5)} else
  if i = 1 then {(0,4),(1,7),(3,3),(4,5),(6,1),(7,6),(8,2)} else
  if i = 2 then {(0,7),(1,5),(2,1),(4,2),(5,0),(6,4),(8,6)} else
  if i = 3 then {(0,5),(1,2),(4,7),(5,6),(6,0),(7,1),(8,4)} else
  ∅
theorem ok0 : OK roots [(6, 9), (10, 33), (65, 12), (129, 18)] c0 w0 := Fast.ok_fast (by decide +kernel)
def c1 (a : ℕ) : Shade :=
  if a == 21 then 8 else
  if a == 112 then 7 else
  if a == 162 then 8 else
  if a == 200 then 5 else
  if a == 259 then 4 else
  if a == 296 then 3 else
  if a == 324 then 1 else
  if a == 400 then 0 else
  if a == 6 then 0 else
  if a == 9 then 0 else
  if a == 10 then 1 else
  if a == 12 then 2 else
  if a == 18 then 3 else
  if a == 24 then 4 else
  if a == 33 then 1 else
  if a == 36 then 5 else
  if a == 65 then 2 else
  if a == 66 then 6 else
  if a == 129 then 6 else
  if a == 132 then 7 else
  0
def w1 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,7),(1,5),(2,3),(3,6),(4,2),(6,0),(7,4)} else
  if i = 1 then {(1,2),(2,6),(3,7),(4,1),(5,4),(7,3),(8,5)} else
  if i = 2 then {(0,3),(1,7),(4,5),(5,0),(6,4),(7,2),(8,6)} else
  if i = 3 then {(0,5),(2,4),(4,6),(5,2),(6,3),(7,1),(8,7)} else
  ∅
theorem ok1 : OK roots [(6, 9), (10, 33), (65, 12), (129, 66)] c1 w1 := Fast.ok_fast (by decide +kernel)
def c2 (a : ℕ) : Shade :=
  if a == 21 then 7 else
  if a == 112 then 8 else
  if a == 162 then 4 else
  if a == 200 then 5 else
  if a == 259 then 8 else
  if a == 296 then 3 else
  if a == 324 then 1 else
  if a == 400 then 2 else
  if a == 6 then 0 else
  if a == 9 then 0 else
  if a == 10 then 1 else
  if a == 12 then 2 else
  if a == 18 then 3 else
  if a == 24 then 4 else
  if a == 33 then 1 else
  if a == 36 then 5 else
  if a == 65 then 6 else
  if a == 66 then 7 else
  if a == 129 then 3 else
  if a == 132 then 6 else
  0
def w2 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,6),(2,3),(4,5),(5,7),(6,2),(7,0),(8,4)} else
  if i = 1 then {(0,2),(2,4),(3,7),(4,6),(6,0),(7,1),(8,5)} else
  if i = 2 then {(0,4),(1,5),(4,0),(5,2),(6,3),(7,7),(8,6)} else
  if i = 3 then {(0,5),(1,2),(3,6),(4,1),(5,0),(6,4),(8,7)} else
  ∅
theorem ok2 : OK roots [(6, 9), (10, 33), (65, 132), (129, 18)] c2 w2 := Fast.ok_fast (by decide +kernel)
def c3 (a : ℕ) : Shade :=
  if a == 21 then 8 else
  if a == 112 then 0 else
  if a == 162 then 8 else
  if a == 200 then 5 else
  if a == 259 then 2 else
  if a == 296 then 3 else
  if a == 324 then 4 else
  if a == 400 then 1 else
  if a == 6 then 0 else
  if a == 9 then 0 else
  if a == 10 then 1 else
  if a == 12 then 2 else
  if a == 18 then 3 else
  if a == 24 then 4 else
  if a == 33 then 1 else
  if a == 36 then 5 else
  if a == 65 then 6 else
  if a == 66 then 7 else
  if a == 129 then 7 else
  if a == 132 then 6 else
  0
def w3 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,4),(1,6),(2,7),(4,5),(6,2),(7,3),(8,0)} else
  if i = 1 then {(1,4),(2,3),(3,7),(4,2),(5,6),(7,0),(8,5)} else
  if i = 2 then {(0,5),(2,1),(4,7),(5,2),(6,3),(7,4),(8,6)} else
  if i = 3 then {(0,3),(1,5),(3,6),(5,4),(6,1),(7,2),(8,7)} else
  ∅
theorem ok3 : OK roots [(6, 9), (10, 33), (65, 132), (129, 66)] c3 w3 := Fast.ok_fast (by decide +kernel)
def c4 (a : ℕ) : Shade :=
  if a == 21 then 6 else
  if a == 112 then 7 else
  if a == 162 then 8 else
  if a == 200 then 5 else
  if a == 259 then 4 else
  if a == 296 then 3 else
  if a == 324 then 8 else
  if a == 400 then 1 else
  if a == 6 then 0 else
  if a == 9 then 0 else
  if a == 10 then 1 else
  if a == 12 then 2 else
  if a == 18 then 3 else
  if a == 24 then 4 else
  if a == 33 then 5 else
  if a == 36 then 1 else
  if a == 65 then 2 else
  if a == 66 then 6 else
  if a == 129 then 3 else
  if a == 132 then 7 else
  0
def w4 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,3),(3,7),(4,5),(5,2),(6,4),(7,6),(8,0)} else
  if i = 1 then {(0,7),(1,2),(3,6),(5,0),(6,1),(7,4),(8,5)} else
  if i = 2 then {(1,7),(2,5),(4,0),(5,4),(6,3),(7,2),(8,6)} else
  if i = 3 then {(0,1),(1,5),(2,4),(4,2),(5,6),(7,0),(8,7)} else
  ∅
theorem ok4 : OK roots [(6, 9), (10, 36), (65, 12), (129, 18)] c4 w4 := Fast.ok_fast (by decide +kernel)
def c5 (a : ℕ) : Shade :=
  if a == 21 then 8 else
  if a == 112 then 7 else
  if a == 162 then 2 else
  if a == 200 then 5 else
  if a == 259 then 4 else
  if a == 296 then 8 else
  if a == 324 then 3 else
  if a == 400 then 0 else
  if a == 6 then 0 else
  if a == 9 then 0 else
  if a == 10 then 1 else
  if a == 12 then 2 else
  if a == 18 then 3 else
  if a == 24 then 4 else
  if a == 33 then 5 else
  if a == 36 then 1 else
  if a == 65 then 2 else
  if a == 66 then 6 else
  if a == 129 then 6 else
  if a == 132 then 7 else
  0
def w5 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,7),(1,5),(2,4),(3,6),(4,1),(5,3),(8,2)} else
  if i = 1 then {(0,3),(1,7),(4,6),(5,4),(6,0),(7,1),(8,5)} else
  if i = 2 then {(0,1),(3,7),(4,5),(5,0),(6,4),(7,3),(8,6)} else
  if i = 3 then {(2,5),(3,3),(4,2),(5,6),(6,1),(7,4),(8,7)} else
  ∅
theorem ok5 : OK roots [(6, 9), (10, 36), (65, 12), (129, 66)] c5 w5 := Fast.ok_fast (by decide +kernel)
def c6 (a : ℕ) : Shade :=
  if a == 21 then 7 else
  if a == 112 then 2 else
  if a == 162 then 8 else
  if a == 200 then 5 else
  if a == 259 then 4 else
  if a == 296 then 3 else
  if a == 324 then 8 else
  if a == 400 then 0 else
  if a == 6 then 0 else
  if a == 9 then 0 else
  if a == 10 then 1 else
  if a == 12 then 2 else
  if a == 18 then 3 else
  if a == 24 then 4 else
  if a == 33 then 5 else
  if a == 36 then 1 else
  if a == 65 then 6 else
  if a == 66 then 7 else
  if a == 129 then 3 else
  if a == 132 then 6 else
  0
def w6 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,6),(3,7),(4,1),(5,4),(6,0),(7,2),(8,5)} else
  if i = 1 then {(0,1),(1,5),(2,4),(4,6),(6,3),(7,7),(8,2)} else
  if i = 2 then {(1,2),(2,3),(4,5),(5,7),(6,4),(7,1),(8,6)} else
  if i = 3 then {(0,2),(2,5),(3,6),(5,0),(6,1),(7,4),(8,7)} else
  ∅
theorem ok6 : OK roots [(6, 9), (10, 36), (65, 132), (129, 18)] c6 w6 := Fast.ok_fast (by decide +kernel)
def c7 (a : ℕ) : Shade :=
  if a == 21 then 8 else
  if a == 112 then 0 else
  if a == 162 then 8 else
  if a == 200 then 5 else
  if a == 259 then 2 else
  if a == 296 then 3 else
  if a == 324 then 4 else
  if a == 400 then 1 else
  if a == 6 then 0 else
  if a == 9 then 0 else
  if a == 10 then 1 else
  if a == 12 then 2 else
  if a == 18 then 3 else
  if a == 24 then 4 else
  if a == 33 then 5 else
  if a == 36 then 1 else
  if a == 65 then 6 else
  if a == 66 then 7 else
  if a == 129 then 7 else
  if a == 132 then 6 else
  0
def w7 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,5),(2,3),(3,7),(4,2),(5,6),(7,4),(8,0)} else
  if i = 1 then {(0,3),(1,4),(3,6),(4,7),(6,2),(7,0),(8,5)} else
  if i = 2 then {(0,1),(2,7),(4,5),(5,4),(6,3),(7,2),(8,6)} else
  if i = 3 then {(0,4),(1,6),(2,5),(5,2),(6,1),(7,3),(8,7)} else
  ∅
theorem ok7 : OK roots [(6, 9), (10, 36), (65, 132), (129, 66)] c7 w7 := Fast.ok_fast (by decide +kernel)
def c8 (a : ℕ) : Shade :=
  if a == 21 then 6 else
  if a == 112 then 7 else
  if a == 162 then 1 else
  if a == 200 then 8 else
  if a == 259 then 8 else
  if a == 296 then 4 else
  if a == 324 then 2 else
  if a == 400 then 5 else
  if a == 6 then 0 else
  if a == 9 then 1 else
  if a == 10 then 2 else
  if a == 12 then 3 else
  if a == 18 then 4 else
  if a == 24 then 0 else
  if a == 33 then 2 else
  if a == 36 then 5 else
  if a == 65 then 3 else
  if a == 66 then 6 else
  if a == 129 then 4 else
  if a == 132 then 7 else
  0
def w8 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,0),(1,3),(3,7),(4,2),(6,5),(7,6),(8,1)} else
  if i = 1 then {(0,5),(1,7),(2,1),(4,3),(5,6),(6,0),(7,2)} else
  if i = 2 then {(0,7),(3,5),(4,1),(5,0),(6,4),(7,3),(8,6)} else
  if i = 3 then {(1,5),(2,4),(3,6),(5,3),(6,1),(7,0),(8,7)} else
  ∅
theorem ok8 : OK roots [(6, 24), (10, 33), (65, 12), (129, 18)] c8 w8 := Fast.ok_fast (by decide +kernel)
def c9 (a : ℕ) : Shade :=
  if a == 21 then 8 else
  if a == 112 then 7 else
  if a == 162 then 3 else
  if a == 200 then 4 else
  if a == 259 then 5 else
  if a == 296 then 8 else
  if a == 324 then 1 else
  if a == 400 then 2 else
  if a == 6 then 0 else
  if a == 9 then 1 else
  if a == 10 then 2 else
  if a == 12 then 3 else
  if a == 18 then 4 else
  if a == 24 then 0 else
  if a == 33 then 2 else
  if a == 36 then 5 else
  if a == 65 then 3 else
  if a == 66 then 6 else
  if a == 129 then 6 else
  if a == 132 then 7 else
  0
def w9 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,6),(3,7),(4,1),(5,4),(6,5),(7,0),(8,3)} else
  if i = 1 then {(0,7),(2,2),(3,6),(4,5),(5,0),(7,1),(8,4)} else
  if i = 2 then {(0,0),(1,7),(2,4),(3,5),(5,1),(6,2),(8,6)} else
  if i = 3 then {(0,4),(1,1),(4,3),(5,6),(6,0),(7,5),(8,7)} else
  ∅
theorem ok9 : OK roots [(6, 24), (10, 33), (65, 12), (129, 66)] c9 w9 := Fast.ok_fast (by decide +kernel)
def c10 (a : ℕ) : Shade :=
  if a == 21 then 8 else
  if a == 112 then 3 else
  if a == 162 then 1 else
  if a == 200 then 8 else
  if a == 259 then 5 else
  if a == 296 then 7 else
  if a == 324 then 4 else
  if a == 400 then 2 else
  if a == 6 then 0 else
  if a == 9 then 1 else
  if a == 10 then 2 else
  if a == 12 then 3 else
  if a == 18 then 4 else
  if a == 24 then 0 else
  if a == 33 then 2 else
  if a == 36 then 5 else
  if a == 65 then 6 else
  if a == 66 then 7 else
  if a == 129 then 4 else
  if a == 132 then 6 else
  0
def w10 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,3),(1,6),(4,5),(5,4),(6,0),(7,7),(8,1)} else
  if i = 1 then {(0,7),(2,2),(4,6),(5,0),(6,1),(7,5),(8,3)} else
  if i = 2 then {(1,3),(2,7),(3,5),(4,1),(5,6),(6,2),(7,0)} else
  if i = 3 then {(0,0),(2,1),(3,4),(4,7),(6,5),(7,3),(8,6)} else
  ∅
theorem ok10 : OK roots [(6, 24), (10, 33), (65, 132), (129, 18)] c10 w10 := Fast.ok_fast (by decide +kernel)
def c11 (a : ℕ) : Shade :=
  if a == 21 then 8 else
  if a == 112 then 3 else
  if a == 162 then 1 else
  if a == 200 then 8 else
  if a == 259 then 5 else
  if a == 296 then 6 else
  if a == 324 then 4 else
  if a == 400 then 2 else
  if a == 6 then 0 else
  if a == 9 then 1 else
  if a == 10 then 2 else
  if a == 12 then 3 else
  if a == 18 then 4 else
  if a == 24 then 0 else
  if a == 33 then 2 else
  if a == 36 then 5 else
  if a == 65 then 6 else
  if a == 66 then 7 else
  if a == 129 then 7 else
  if a == 132 then 6 else
  0
def w11 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,1),(3,7),(4,5),(5,4),(6,2),(7,0),(8,3)} else
  if i = 1 then {(0,4),(1,6),(2,7),(4,1),(5,0),(6,5),(7,3)} else
  if i = 2 then {(0,3),(3,5),(4,6),(5,7),(6,0),(7,4),(8,1)} else
  if i = 3 then {(0,0),(1,3),(2,2),(3,4),(6,1),(7,5),(8,7)} else
  ∅
theorem ok11 : OK roots [(6, 24), (10, 33), (65, 132), (129, 66)] c11 w11 := Fast.ok_fast (by decide +kernel)
def c12 (a : ℕ) : Shade :=
  if a == 21 then 6 else
  if a == 112 then 7 else
  if a == 162 then 3 else
  if a == 200 then 8 else
  if a == 259 then 8 else
  if a == 296 then 4 else
  if a == 324 then 1 else
  if a == 400 then 5 else
  if a == 6 then 0 else
  if a == 9 then 1 else
  if a == 10 then 2 else
  if a == 12 then 3 else
  if a == 18 then 4 else
  if a == 24 then 0 else
  if a == 33 then 5 else
  if a == 36 then 2 else
  if a == 65 then 3 else
  if a == 66 then 6 else
  if a == 129 then 4 else
  if a == 132 then 7 else
  0
def w12 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,0),(1,7),(3,5),(5,6),(6,2),(7,1),(8,3)} else
  if i = 1 then {(0,7),(1,1),(2,4),(4,2),(6,5),(7,6),(8,0)} else
  if i = 2 then {(1,5),(3,7),(4,1),(5,0),(6,4),(7,2),(8,6)} else
  if i = 3 then {(0,2),(2,5),(3,6),(4,3),(5,1),(7,0),(8,7)} else
  ∅
theorem ok12 : OK roots [(6, 24), (10, 36), (65, 12), (129, 18)] c12 w12 := Fast.ok_fast (by decide +kernel)
def c13 (a : ℕ) : Shade :=
  if a == 21 then 8 else
  if a == 112 then 1 else
  if a == 162 then 3 else
  if a == 200 then 5 else
  if a == 259 then 7 else
  if a == 296 then 8 else
  if a == 324 then 4 else
  if a == 400 then 2 else
  if a == 6 then 0 else
  if a == 9 then 1 else
  if a == 10 then 2 else
  if a == 12 then 3 else
  if a == 18 then 4 else
  if a == 24 then 0 else
  if a == 33 then 5 else
  if a == 36 then 2 else
  if a == 65 then 3 else
  if a == 66 then 6 else
  if a == 129 then 6 else
  if a == 132 then 7 else
  0
def w13 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,5),(2,6),(4,3),(5,0),(6,7),(7,4),(8,1)} else
  if i = 1 then {(0,4),(1,1),(2,5),(3,6),(4,7),(7,0),(8,3)} else
  if i = 2 then {(0,2),(3,4),(4,6),(5,7),(6,0),(7,1),(8,5)} else
  if i = 3 then {(0,0),(2,1),(3,7),(4,5),(5,4),(6,2),(8,6)} else
  ∅
theorem ok13 : OK roots [(6, 24), (10, 36), (65, 12), (129, 66)] c13 w13 := Fast.ok_fast (by decide +kernel)
def c14 (a : ℕ) : Shade :=
  if a == 21 then 7 else
  if a == 112 then 1 else
  if a == 162 then 8 else
  if a == 200 then 5 else
  if a == 259 then 3 else
  if a == 296 then 4 else
  if a == 324 then 8 else
  if a == 400 then 2 else
  if a == 6 then 0 else
  if a == 9 then 1 else
  if a == 10 then 2 else
  if a == 12 then 3 else
  if a == 18 then 4 else
  if a == 24 then 0 else
  if a == 33 then 5 else
  if a == 36 then 2 else
  if a == 65 then 6 else
  if a == 66 then 7 else
  if a == 129 then 4 else
  if a == 132 then 6 else
  0
def w14 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,5),(3,6),(4,3),(5,0),(6,4),(7,7),(8,1)} else
  if i = 1 then {(0,0),(1,6),(2,1),(5,7),(6,2),(7,3),(8,5)} else
  if i = 2 then {(2,4),(3,7),(4,5),(5,3),(6,0),(7,1),(8,6)} else
  if i = 3 then {(0,2),(1,1),(2,5),(4,6),(6,3),(7,0),(8,7)} else
  ∅
theorem ok14 : OK roots [(6, 24), (10, 36), (65, 132), (129, 18)] c14 w14 := Fast.ok_fast (by decide +kernel)
def c15 (a : ℕ) : Shade :=
  if a == 21 then 8 else
  if a == 112 then 1 else
  if a == 162 then 8 else
  if a == 200 then 5 else
  if a == 259 then 3 else
  if a == 296 then 6 else
  if a == 324 then 4 else
  if a == 400 then 2 else
  if a == 6 then 0 else
  if a == 9 then 1 else
  if a == 10 then 2 else
  if a == 12 then 3 else
  if a == 18 then 4 else
  if a == 24 then 0 else
  if a == 33 then 5 else
  if a == 36 then 2 else
  if a == 65 then 6 else
  if a == 66 then 7 else
  if a == 129 then 7 else
  if a == 132 then 6 else
  0
def w15 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,0),(2,5),(4,6),(5,7),(6,3),(7,4),(8,1)} else
  if i = 1 then {(0,4),(1,1),(3,7),(4,5),(5,3),(6,2),(7,0)} else
  if i = 2 then {(1,6),(2,7),(4,3),(5,4),(6,0),(7,1),(8,5)} else
  if i = 3 then {(0,2),(1,5),(2,1),(3,4),(5,0),(7,3),(8,7)} else
  ∅
theorem ok15 : OK roots [(6, 24), (10, 36), (65, 132), (129, 66)] c15 w15 := Fast.ok_fast (by decide +kernel)
theorem solved : Universal roots := by
  apply universal (gs := groups) (by decide +kernel)
  intro B h
  rw [show paths groups = [[(6, 9), (10, 33), (65, 12), (129, 18)], [(6, 9), (10, 33), (65, 12), (129, 66)], [(6, 9), (10, 33), (65, 132), (129, 18)], [(6, 9), (10, 33), (65, 132), (129, 66)], [(6, 9), (10, 36), (65, 12), (129, 18)], [(6, 9), (10, 36), (65, 12), (129, 66)], [(6, 9), (10, 36), (65, 132), (129, 18)], [(6, 9), (10, 36), (65, 132), (129, 66)], [(6, 24), (10, 33), (65, 12), (129, 18)], [(6, 24), (10, 33), (65, 12), (129, 66)], [(6, 24), (10, 33), (65, 132), (129, 18)], [(6, 24), (10, 33), (65, 132), (129, 66)], [(6, 24), (10, 36), (65, 12), (129, 18)], [(6, 24), (10, 36), (65, 12), (129, 66)], [(6, 24), (10, 36), (65, 132), (129, 18)], [(6, 24), (10, 36), (65, 132), (129, 66)]] by decide +kernel] at h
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
end EFL13M33Three.QuadNine.Fork7.PoolY0807

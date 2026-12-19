module
public import EFL13.M33Three.QuadNineCheck7
public import EFL13.M33Three.QuadNinePoolFast
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork7.PoolY0803
open LL Finset
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
def roots : Rep := [11, 112, 148, 168, 194, 280, 292, 321]
def groups : List Fork := [(5, 18, 34), (6, 17, 33), (12, 129, 384), (258, 68, 72)]
def c0 (a : ℕ) : Shade :=
  if a == 11 then 7 else
  if a == 112 then 2 else
  if a == 148 then 6 else
  if a == 168 then 5 else
  if a == 194 then 8 else
  if a == 280 then 3 else
  if a == 292 then 8 else
  if a == 321 then 4 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 12 then 2 else
  if a == 17 then 1 else
  if a == 18 then 0 else
  if a == 33 then 3 else
  if a == 34 then 4 else
  if a == 68 then 5 else
  if a == 72 then 6 else
  if a == 129 then 2 else
  if a == 258 then 5 else
  if a == 384 then 7 else
  0
def w0 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,2),(2,3),(4,4),(5,6),(6,7),(7,1),(8,0)} else
  if i = 1 then {(1,6),(2,4),(3,0),(4,5),(5,7),(7,3),(8,1)} else
  if i = 2 then {(0,6),(1,3),(3,4),(4,7),(5,1),(7,0),(8,2)} else
  if i = 3 then {(0,5),(2,7),(3,1),(5,0),(6,3),(7,4),(8,6)} else
  ∅
theorem ok0 : OK roots [(5, 18), (6, 17), (12, 129), (258, 68)] c0 w0 := Fast.ok_fast (by decide +kernel)
def c1 (a : ℕ) : Shade :=
  if a == 11 then 5 else
  if a == 112 then 7 else
  if a == 148 then 6 else
  if a == 168 then 1 else
  if a == 194 then 8 else
  if a == 280 then 3 else
  if a == 292 then 8 else
  if a == 321 then 4 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 12 then 2 else
  if a == 17 then 1 else
  if a == 18 then 0 else
  if a == 33 then 3 else
  if a == 34 then 4 else
  if a == 68 then 5 else
  if a == 72 then 6 else
  if a == 129 then 2 else
  if a == 258 then 6 else
  if a == 384 then 7 else
  0
def w1 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,6),(1,2),(2,3),(3,7),(5,5),(7,4),(8,0)} else
  if i = 1 then {(2,7),(3,0),(4,4),(5,2),(6,3),(7,5),(8,1)} else
  if i = 2 then {(0,7),(1,3),(2,4),(4,5),(5,0),(6,1),(8,2)} else
  if i = 3 then {(1,7),(3,4),(4,2),(5,6),(6,0),(7,3),(8,5)} else
  ∅
theorem ok1 : OK roots [(5, 18), (6, 17), (12, 129), (258, 72)] c1 w1 := Fast.ok_fast (by decide +kernel)
def c2 (a : ℕ) : Shade :=
  if a == 11 then 8 else
  if a == 112 then 2 else
  if a == 148 then 6 else
  if a == 168 then 5 else
  if a == 194 then 3 else
  if a == 280 then 7 else
  if a == 292 then 8 else
  if a == 321 then 4 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 12 then 2 else
  if a == 17 then 1 else
  if a == 18 then 0 else
  if a == 33 then 3 else
  if a == 34 then 4 else
  if a == 68 then 5 else
  if a == 72 then 6 else
  if a == 129 then 7 else
  if a == 258 then 5 else
  if a == 384 then 2 else
  0
def w2 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,5),(2,3),(3,1),(4,4),(5,0),(6,7),(8,6)} else
  if i = 1 then {(0,6),(1,2),(2,7),(3,0),(4,3),(5,1),(7,4)} else
  if i = 2 then {(0,2),(1,6),(3,4),(5,7),(6,1),(7,0),(8,3)} else
  if i = 3 then {(1,7),(2,4),(3,3),(4,5),(5,6),(6,0),(8,1)} else
  ∅
theorem ok2 : OK roots [(5, 18), (6, 17), (12, 384), (258, 68)] c2 w2 := Fast.ok_fast (by decide +kernel)
def c3 (a : ℕ) : Shade :=
  if a == 11 then 5 else
  if a == 112 then 7 else
  if a == 148 then 6 else
  if a == 168 then 1 else
  if a == 194 then 8 else
  if a == 280 then 3 else
  if a == 292 then 8 else
  if a == 321 then 4 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 12 then 2 else
  if a == 17 then 1 else
  if a == 18 then 0 else
  if a == 33 then 3 else
  if a == 34 then 4 else
  if a == 68 then 5 else
  if a == 72 then 6 else
  if a == 129 then 7 else
  if a == 258 then 6 else
  if a == 384 then 2 else
  0
def w3 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,3),(2,4),(3,7),(5,2),(6,1),(7,5),(8,0)} else
  if i = 1 then {(0,2),(2,7),(4,5),(5,0),(6,3),(7,4),(8,1)} else
  if i = 2 then {(1,7),(2,3),(3,4),(4,2),(5,6),(6,0),(8,5)} else
  if i = 3 then {(0,6),(1,2),(3,0),(4,4),(5,5),(7,3),(8,7)} else
  ∅
theorem ok3 : OK roots [(5, 18), (6, 17), (12, 384), (258, 72)] c3 w3 := Fast.ok_fast (by decide +kernel)
def c4 (a : ℕ) : Shade :=
  if a == 11 then 8 else
  if a == 112 then 7 else
  if a == 148 then 6 else
  if a == 168 then 0 else
  if a == 194 then 3 else
  if a == 280 then 1 else
  if a == 292 then 8 else
  if a == 321 then 4 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 12 then 2 else
  if a == 17 then 3 else
  if a == 18 then 0 else
  if a == 33 then 1 else
  if a == 34 then 4 else
  if a == 68 then 5 else
  if a == 72 then 6 else
  if a == 129 then 2 else
  if a == 258 then 5 else
  if a == 384 then 7 else
  0
def w4 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,5),(1,6),(2,7),(3,3),(4,2),(7,4),(8,0)} else
  if i = 1 then {(1,2),(2,4),(3,7),(5,6),(6,1),(7,5),(8,3)} else
  if i = 2 then {(0,6),(1,7),(3,5),(4,4),(5,3),(6,2),(7,1)} else
  if i = 3 then {(0,7),(2,3),(3,4),(4,5),(5,2),(6,0),(8,6)} else
  ∅
theorem ok4 : OK roots [(5, 18), (6, 33), (12, 129), (258, 68)] c4 w4 := Fast.ok_fast (by decide +kernel)
def c5 (a : ℕ) : Shade :=
  if a == 11 then 8 else
  if a == 112 then 7 else
  if a == 148 then 6 else
  if a == 168 then 5 else
  if a == 194 then 3 else
  if a == 280 then 1 else
  if a == 292 then 8 else
  if a == 321 then 4 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 12 then 2 else
  if a == 17 then 3 else
  if a == 18 then 0 else
  if a == 33 then 1 else
  if a == 34 then 4 else
  if a == 68 then 5 else
  if a == 72 then 6 else
  if a == 129 then 2 else
  if a == 258 then 6 else
  if a == 384 then 7 else
  0
def w5 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,6),(1,5),(2,7),(3,3),(4,4),(5,0),(8,2)} else
  if i = 1 then {(1,7),(2,4),(3,0),(4,5),(5,6),(6,2),(8,3)} else
  if i = 2 then {(0,5),(3,7),(4,2),(5,3),(6,1),(7,4),(8,0)} else
  if i = 3 then {(0,7),(1,2),(2,3),(3,4),(6,0),(7,1),(8,5)} else
  ∅
theorem ok5 : OK roots [(5, 18), (6, 33), (12, 129), (258, 72)] c5 w5 := Fast.ok_fast (by decide +kernel)
def c6 (a : ℕ) : Shade :=
  if a == 11 then 8 else
  if a == 112 then 7 else
  if a == 148 then 6 else
  if a == 168 then 5 else
  if a == 194 then 3 else
  if a == 280 then 1 else
  if a == 292 then 8 else
  if a == 321 then 4 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 12 then 2 else
  if a == 17 then 3 else
  if a == 18 then 0 else
  if a == 33 then 1 else
  if a == 34 then 4 else
  if a == 68 then 5 else
  if a == 72 then 6 else
  if a == 129 then 7 else
  if a == 258 then 5 else
  if a == 384 then 2 else
  0
def w6 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,5),(1,2),(2,7),(3,3),(4,4),(5,6),(8,0)} else
  if i = 1 then {(0,6),(1,7),(2,4),(3,0),(5,2),(6,1),(8,3)} else
  if i = 2 then {(0,2),(3,7),(4,5),(5,3),(6,0),(7,4),(8,6)} else
  if i = 3 then {(1,6),(2,3),(3,4),(4,2),(5,0),(7,1),(8,7)} else
  ∅
theorem ok6 : OK roots [(5, 18), (6, 33), (12, 384), (258, 68)] c6 w6 := Fast.ok_fast (by decide +kernel)
def c7 (a : ℕ) : Shade :=
  if a == 11 then 5 else
  if a == 112 then 7 else
  if a == 148 then 6 else
  if a == 168 then 0 else
  if a == 194 then 8 else
  if a == 280 then 8 else
  if a == 292 then 3 else
  if a == 321 then 4 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 12 then 2 else
  if a == 17 then 3 else
  if a == 18 then 0 else
  if a == 33 then 1 else
  if a == 34 then 4 else
  if a == 68 then 5 else
  if a == 72 then 6 else
  if a == 129 then 7 else
  if a == 258 then 6 else
  if a == 384 then 2 else
  0
def w7 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,2),(2,4),(3,7),(4,1),(6,3),(7,5),(8,0)} else
  if i = 1 then {(0,6),(1,7),(3,4),(4,5),(5,2),(7,3),(8,1)} else
  if i = 2 then {(2,7),(3,3),(4,2),(5,6),(6,1),(7,4),(8,5)} else
  if i = 3 then {(0,2),(1,3),(4,4),(5,5),(6,0),(7,1),(8,7)} else
  ∅
theorem ok7 : OK roots [(5, 18), (6, 33), (12, 384), (258, 72)] c7 w7 := Fast.ok_fast (by decide +kernel)
def c8 (a : ℕ) : Shade :=
  if a == 11 then 7 else
  if a == 112 then 2 else
  if a == 148 then 6 else
  if a == 168 then 8 else
  if a == 194 then 4 else
  if a == 280 then 0 else
  if a == 292 then 3 else
  if a == 321 then 8 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 12 then 2 else
  if a == 17 then 1 else
  if a == 18 then 3 else
  if a == 33 then 4 else
  if a == 34 then 0 else
  if a == 68 then 5 else
  if a == 72 then 6 else
  if a == 129 then 2 else
  if a == 258 then 5 else
  if a == 384 then 7 else
  0
def w8 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,5),(1,6),(3,3),(4,4),(5,1),(6,7),(8,2)} else
  if i = 1 then {(0,6),(1,2),(3,4),(4,7),(5,5),(6,1),(7,3)} else
  if i = 2 then {(0,3),(2,7),(3,5),(5,6),(6,0),(7,1),(8,4)} else
  if i = 3 then {(2,4),(3,1),(4,5),(5,7),(6,3),(7,0),(8,6)} else
  ∅
theorem ok8 : OK roots [(5, 34), (6, 17), (12, 129), (258, 68)] c8 w8 := Fast.ok_fast (by decide +kernel)
def c9 (a : ℕ) : Shade :=
  if a == 11 then 7 else
  if a == 112 then 2 else
  if a == 148 then 4 else
  if a == 168 then 5 else
  if a == 194 then 8 else
  if a == 280 then 0 else
  if a == 292 then 8 else
  if a == 321 then 3 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 12 then 2 else
  if a == 17 then 1 else
  if a == 18 then 3 else
  if a == 33 then 4 else
  if a == 34 then 0 else
  if a == 68 then 5 else
  if a == 72 then 6 else
  if a == 129 then 2 else
  if a == 258 then 6 else
  if a == 384 then 7 else
  0
def w9 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,6),(1,5),(4,7),(5,3),(6,4),(7,1),(8,2)} else
  if i = 1 then {(1,2),(2,7),(3,4),(4,5),(5,6),(6,1),(7,3)} else
  if i = 2 then {(0,5),(3,3),(4,6),(5,1),(6,7),(7,0),(8,4)} else
  if i = 3 then {(1,4),(2,3),(3,1),(5,7),(6,0),(7,6),(8,5)} else
  ∅
theorem ok9 : OK roots [(5, 34), (6, 17), (12, 129), (258, 72)] c9 w9 := Fast.ok_fast (by decide +kernel)
def c10 (a : ℕ) : Shade :=
  if a == 11 then 8 else
  if a == 112 then 7 else
  if a == 148 then 6 else
  if a == 168 then 1 else
  if a == 194 then 4 else
  if a == 280 then 0 else
  if a == 292 then 8 else
  if a == 321 then 3 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 12 then 2 else
  if a == 17 then 1 else
  if a == 18 then 3 else
  if a == 33 then 4 else
  if a == 34 then 0 else
  if a == 68 then 5 else
  if a == 72 then 6 else
  if a == 129 then 7 else
  if a == 258 then 5 else
  if a == 384 then 2 else
  0
def w10 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,5),(1,6),(2,3),(3,7),(4,4),(5,2),(8,1)} else
  if i = 1 then {(0,6),(2,7),(4,5),(5,3),(6,2),(7,0),(8,4)} else
  if i = 2 then {(1,7),(3,4),(4,2),(5,5),(6,0),(7,3),(8,6)} else
  if i = 3 then {(1,2),(2,4),(3,3),(5,6),(6,1),(7,5),(8,7)} else
  ∅
theorem ok10 : OK roots [(5, 34), (6, 17), (12, 384), (258, 68)] c10 w10 := Fast.ok_fast (by decide +kernel)
def c11 (a : ℕ) : Shade :=
  if a == 11 then 5 else
  if a == 112 then 7 else
  if a == 148 then 6 else
  if a == 168 then 8 else
  if a == 194 then 4 else
  if a == 280 then 0 else
  if a == 292 then 3 else
  if a == 321 then 8 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 12 then 2 else
  if a == 17 then 1 else
  if a == 18 then 3 else
  if a == 33 then 4 else
  if a == 34 then 0 else
  if a == 68 then 5 else
  if a == 72 then 6 else
  if a == 129 then 7 else
  if a == 258 then 6 else
  if a == 384 then 2 else
  0
def w11 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,2),(1,7),(2,4),(3,3),(4,5),(5,1),(7,0)} else
  if i = 1 then {(1,2),(2,7),(3,1),(5,6),(6,3),(7,5),(8,4)} else
  if i = 2 then {(0,6),(3,7),(4,4),(5,2),(6,1),(7,3),(8,5)} else
  if i = 3 then {(0,3),(3,4),(4,2),(5,5),(6,0),(7,1),(8,7)} else
  ∅
theorem ok11 : OK roots [(5, 34), (6, 17), (12, 384), (258, 72)] c11 w11 := Fast.ok_fast (by decide +kernel)
def c12 (a : ℕ) : Shade :=
  if a == 11 then 8 else
  if a == 112 then 7 else
  if a == 148 then 6 else
  if a == 168 then 5 else
  if a == 194 then 3 else
  if a == 280 then 0 else
  if a == 292 then 8 else
  if a == 321 then 4 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 12 then 2 else
  if a == 17 then 3 else
  if a == 18 then 4 else
  if a == 33 then 1 else
  if a == 34 then 0 else
  if a == 68 then 5 else
  if a == 72 then 6 else
  if a == 129 then 2 else
  if a == 258 then 5 else
  if a == 384 then 7 else
  0
def w12 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,6),(2,7),(3,3),(4,2),(5,4),(6,1),(7,0)} else
  if i = 1 then {(0,7),(3,1),(4,5),(5,6),(6,2),(7,4),(8,3)} else
  if i = 2 then {(0,6),(1,7),(2,3),(3,4),(6,0),(7,1),(8,2)} else
  if i = 3 then {(0,5),(1,2),(2,4),(3,7),(4,1),(5,3),(8,6)} else
  ∅
theorem ok12 : OK roots [(5, 34), (6, 33), (12, 129), (258, 68)] c12 w12 := Fast.ok_fast (by decide +kernel)
def c13 (a : ℕ) : Shade :=
  if a == 11 then 5 else
  if a == 112 then 7 else
  if a == 148 then 6 else
  if a == 168 then 8 else
  if a == 194 then 3 else
  if a == 280 then 0 else
  if a == 292 then 4 else
  if a == 321 then 8 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 12 then 2 else
  if a == 17 then 3 else
  if a == 18 then 4 else
  if a == 33 then 1 else
  if a == 34 then 0 else
  if a == 68 then 5 else
  if a == 72 then 6 else
  if a == 129 then 2 else
  if a == 258 then 6 else
  if a == 384 then 7 else
  0
def w13 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,6),(3,7),(4,2),(5,3),(6,1),(7,4),(8,5)} else
  if i = 1 then {(0,7),(1,2),(2,3),(3,4),(4,5),(6,0),(7,1)} else
  if i = 2 then {(2,7),(3,3),(4,1),(5,5),(6,4),(7,0),(8,2)} else
  if i = 3 then {(0,4),(1,7),(3,1),(5,6),(6,2),(7,5),(8,3)} else
  ∅
theorem ok13 : OK roots [(5, 34), (6, 33), (12, 129), (258, 72)] c13 w13 := Fast.ok_fast (by decide +kernel)
def c14 (a : ℕ) : Shade :=
  if a == 11 then 8 else
  if a == 112 then 7 else
  if a == 148 then 6 else
  if a == 168 then 5 else
  if a == 194 then 3 else
  if a == 280 then 0 else
  if a == 292 then 8 else
  if a == 321 then 4 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 12 then 2 else
  if a == 17 then 3 else
  if a == 18 then 4 else
  if a == 33 then 1 else
  if a == 34 then 0 else
  if a == 68 then 5 else
  if a == 72 then 6 else
  if a == 129 then 7 else
  if a == 258 then 5 else
  if a == 384 then 2 else
  0
def w14 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,2),(2,3),(3,7),(4,5),(5,6),(7,4),(8,1)} else
  if i = 1 then {(0,6),(1,7),(2,4),(3,1),(5,2),(6,0),(8,3)} else
  if i = 2 then {(0,2),(2,7),(3,3),(4,1),(5,4),(7,0),(8,6)} else
  if i = 3 then {(0,5),(1,6),(3,4),(4,2),(5,3),(6,1),(8,7)} else
  ∅
theorem ok14 : OK roots [(5, 34), (6, 33), (12, 384), (258, 68)] c14 w14 := Fast.ok_fast (by decide +kernel)
def c15 (a : ℕ) : Shade :=
  if a == 11 then 5 else
  if a == 112 then 2 else
  if a == 148 then 6 else
  if a == 168 then 3 else
  if a == 194 then 8 else
  if a == 280 then 8 else
  if a == 292 then 7 else
  if a == 321 then 4 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 12 then 2 else
  if a == 17 then 3 else
  if a == 18 then 4 else
  if a == 33 then 1 else
  if a == 34 then 0 else
  if a == 68 then 5 else
  if a == 72 then 6 else
  if a == 129 then 7 else
  if a == 258 then 6 else
  if a == 384 then 2 else
  0
def w15 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,4),(3,7),(4,0),(5,6),(6,1),(7,5),(8,3)} else
  if i = 1 then {(0,2),(1,7),(4,1),(5,4),(6,3),(7,0),(8,5)} else
  if i = 2 then {(1,2),(2,3),(3,4),(4,7),(5,5),(6,0),(7,1)} else
  if i = 3 then {(0,6),(1,3),(3,1),(4,5),(6,7),(7,4),(8,0)} else
  ∅
theorem ok15 : OK roots [(5, 34), (6, 33), (12, 384), (258, 72)] c15 w15 := Fast.ok_fast (by decide +kernel)
theorem solved : Universal roots := by
  apply universal (gs := groups) (by decide +kernel)
  intro B h
  rw [show paths groups = [[(5, 18), (6, 17), (12, 129), (258, 68)], [(5, 18), (6, 17), (12, 129), (258, 72)], [(5, 18), (6, 17), (12, 384), (258, 68)], [(5, 18), (6, 17), (12, 384), (258, 72)], [(5, 18), (6, 33), (12, 129), (258, 68)], [(5, 18), (6, 33), (12, 129), (258, 72)], [(5, 18), (6, 33), (12, 384), (258, 68)], [(5, 18), (6, 33), (12, 384), (258, 72)], [(5, 34), (6, 17), (12, 129), (258, 68)], [(5, 34), (6, 17), (12, 129), (258, 72)], [(5, 34), (6, 17), (12, 384), (258, 68)], [(5, 34), (6, 17), (12, 384), (258, 72)], [(5, 34), (6, 33), (12, 129), (258, 68)], [(5, 34), (6, 33), (12, 129), (258, 72)], [(5, 34), (6, 33), (12, 384), (258, 68)], [(5, 34), (6, 33), (12, 384), (258, 72)]] by decide +kernel] at h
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
end EFL13M33Three.QuadNine.Fork7.PoolY0803

module
public import EFL13.M33Three.QuadNineCheck7
public import EFL13.M33Three.QuadNinePoolFast
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork7.PoolY0823
open LL Finset
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
def roots : Rep := [76, 112, 148, 168, 194, 259, 280, 292]
def groups : List Fork := [(5, 10, 18), (6, 9, 17), (33, 320, 384), (34, 65, 129)]
def c0 (a : ℕ) : Shade :=
  if a == 76 then 7 else
  if a == 112 then 6 else
  if a == 148 then 4 else
  if a == 168 then 8 else
  if a == 194 then 2 else
  if a == 259 then 8 else
  if a == 280 then 5 else
  if a == 292 then 3 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 9 then 1 else
  if a == 10 then 0 else
  if a == 17 then 2 else
  if a == 18 then 3 else
  if a == 33 then 4 else
  if a == 34 then 5 else
  if a == 65 then 5 else
  if a == 129 then 6 else
  if a == 320 then 4 else
  if a == 384 then 7 else
  0
def w0 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,6),(3,4),(4,7),(5,1),(6,3),(7,0),(8,2)} else
  if i = 1 then {(1,6),(2,2),(3,3),(5,7),(6,0),(7,5),(8,1)} else
  if i = 2 then {(0,3),(1,7),(2,5),(3,6),(4,0),(5,2),(7,1)} else
  if i = 3 then {(0,7),(1,4),(3,2),(4,1),(5,0),(7,3),(8,6)} else
  ∅
theorem ok0 : OK roots [(5, 10), (6, 9), (33, 320), (34, 65)] c0 w0 := Fast.ok_fast (by decide +kernel)
def c1 (a : ℕ) : Shade :=
  if a == 76 then 7 else
  if a == 112 then 1 else
  if a == 148 then 6 else
  if a == 168 then 8 else
  if a == 194 then 2 else
  if a == 259 then 8 else
  if a == 280 then 5 else
  if a == 292 then 3 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 9 then 1 else
  if a == 10 then 0 else
  if a == 17 then 2 else
  if a == 18 then 3 else
  if a == 33 then 4 else
  if a == 34 then 5 else
  if a == 65 then 6 else
  if a == 129 then 5 else
  if a == 320 then 4 else
  if a == 384 then 7 else
  0
def w1 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,7),(1,4),(3,2),(4,0),(5,6),(7,3),(8,1)} else
  if i = 1 then {(1,6),(2,2),(3,4),(5,7),(6,3),(7,1),(8,0)} else
  if i = 2 then {(0,3),(1,7),(2,5),(3,6),(4,4),(5,0),(8,2)} else
  if i = 3 then {(2,4),(3,3),(4,7),(5,2),(6,5),(7,0),(8,6)} else
  ∅
theorem ok1 : OK roots [(5, 10), (6, 9), (33, 320), (34, 129)] c1 w1 := Fast.ok_fast (by decide +kernel)
def c2 (a : ℕ) : Shade :=
  if a == 76 then 6 else
  if a == 112 then 1 else
  if a == 148 then 7 else
  if a == 168 then 8 else
  if a == 194 then 2 else
  if a == 259 then 8 else
  if a == 280 then 5 else
  if a == 292 then 3 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 9 then 1 else
  if a == 10 then 0 else
  if a == 17 then 2 else
  if a == 18 then 3 else
  if a == 33 then 4 else
  if a == 34 then 5 else
  if a == 65 then 5 else
  if a == 129 then 6 else
  if a == 320 then 7 else
  if a == 384 then 4 else
  0
def w2 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,7),(1,6),(3,2),(4,4),(5,0),(7,3),(8,1)} else
  if i = 1 then {(1,4),(2,5),(3,3),(4,6),(5,7),(7,0),(8,2)} else
  if i = 2 then {(1,7),(2,2),(3,4),(5,6),(6,3),(7,1),(8,0)} else
  if i = 3 then {(0,3),(2,4),(3,7),(4,0),(5,2),(7,5),(8,6)} else
  ∅
theorem ok2 : OK roots [(5, 10), (6, 9), (33, 384), (34, 65)] c2 w2 := Fast.ok_fast (by decide +kernel)
def c3 (a : ℕ) : Shade :=
  if a == 76 then 4 else
  if a == 112 then 8 else
  if a == 148 then 7 else
  if a == 168 then 3 else
  if a == 194 then 2 else
  if a == 259 then 8 else
  if a == 280 then 5 else
  if a == 292 then 6 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 9 then 1 else
  if a == 10 then 0 else
  if a == 17 then 2 else
  if a == 18 then 3 else
  if a == 33 then 4 else
  if a == 34 then 5 else
  if a == 65 then 6 else
  if a == 129 then 5 else
  if a == 320 then 7 else
  if a == 384 then 4 else
  0
def w3 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,3),(2,2),(3,7),(4,6),(5,0),(6,5),(8,1)} else
  if i = 1 then {(1,7),(2,5),(4,1),(5,2),(6,0),(7,6),(8,3)} else
  if i = 2 then {(1,4),(3,6),(4,0),(5,7),(6,3),(7,1),(8,2)} else
  if i = 3 then {(0,7),(1,6),(2,3),(3,2),(4,4),(5,1),(8,0)} else
  ∅
theorem ok3 : OK roots [(5, 10), (6, 9), (33, 384), (34, 129)] c3 w3 := Fast.ok_fast (by decide +kernel)
def c4 (a : ℕ) : Shade :=
  if a == 76 then 6 else
  if a == 112 then 7 else
  if a == 148 then 4 else
  if a == 168 then 8 else
  if a == 194 then 2 else
  if a == 259 then 8 else
  if a == 280 then 5 else
  if a == 292 then 3 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 9 then 2 else
  if a == 10 then 0 else
  if a == 17 then 1 else
  if a == 18 then 3 else
  if a == 33 then 4 else
  if a == 34 then 5 else
  if a == 65 then 5 else
  if a == 129 then 6 else
  if a == 320 then 4 else
  if a == 384 then 7 else
  0
def w4 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,7),(2,2),(3,4),(4,6),(5,0),(7,3),(8,1)} else
  if i = 1 then {(1,6),(3,7),(4,0),(5,1),(6,3),(7,5),(8,2)} else
  if i = 2 then {(0,3),(1,7),(2,5),(3,1),(4,2),(5,6),(7,0)} else
  if i = 3 then {(1,4),(2,7),(3,3),(5,2),(6,0),(7,1),(8,6)} else
  ∅
theorem ok4 : OK roots [(5, 10), (6, 17), (33, 320), (34, 65)] c4 w4 := Fast.ok_fast (by decide +kernel)
def c5 (a : ℕ) : Shade :=
  if a == 76 then 8 else
  if a == 112 then 7 else
  if a == 148 then 4 else
  if a == 168 then 6 else
  if a == 194 then 2 else
  if a == 259 then 8 else
  if a == 280 then 5 else
  if a == 292 then 3 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 9 then 2 else
  if a == 10 then 0 else
  if a == 17 then 1 else
  if a == 18 then 3 else
  if a == 33 then 4 else
  if a == 34 then 5 else
  if a == 65 then 6 else
  if a == 129 then 5 else
  if a == 320 then 4 else
  if a == 384 then 7 else
  0
def w5 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,7),(1,6),(2,5),(3,1),(4,2),(6,0),(7,3)} else
  if i = 1 then {(1,4),(2,2),(3,7),(4,0),(6,3),(7,1),(8,6)} else
  if i = 2 then {(0,3),(2,7),(3,4),(4,6),(5,2),(6,1),(8,0)} else
  if i = 3 then {(1,7),(2,6),(3,3),(5,1),(6,5),(7,0),(8,2)} else
  ∅
theorem ok5 : OK roots [(5, 10), (6, 17), (33, 320), (34, 129)] c5 w5 := Fast.ok_fast (by decide +kernel)
def c6 (a : ℕ) : Shade :=
  if a == 76 then 4 else
  if a == 112 then 6 else
  if a == 148 then 8 else
  if a == 168 then 7 else
  if a == 194 then 2 else
  if a == 259 then 8 else
  if a == 280 then 5 else
  if a == 292 then 3 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 9 then 2 else
  if a == 10 then 0 else
  if a == 17 then 1 else
  if a == 18 then 3 else
  if a == 33 then 4 else
  if a == 34 then 5 else
  if a == 65 then 5 else
  if a == 129 then 6 else
  if a == 320 then 7 else
  if a == 384 then 4 else
  0
def w6 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,7),(1,4),(2,6),(3,1),(4,2),(5,0),(7,3)} else
  if i = 1 then {(1,7),(2,5),(3,6),(4,0),(6,3),(7,1),(8,2)} else
  if i = 2 then {(0,3),(1,6),(2,2),(4,7),(5,1),(7,5),(8,0)} else
  if i = 3 then {(2,7),(3,3),(4,4),(5,2),(6,1),(7,0),(8,6)} else
  ∅
theorem ok6 : OK roots [(5, 10), (6, 17), (33, 384), (34, 65)] c6 w6 := Fast.ok_fast (by decide +kernel)
def c7 (a : ℕ) : Shade :=
  if a == 76 then 4 else
  if a == 112 then 8 else
  if a == 148 then 7 else
  if a == 168 then 6 else
  if a == 194 then 2 else
  if a == 259 then 8 else
  if a == 280 then 5 else
  if a == 292 then 3 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 9 then 2 else
  if a == 10 then 0 else
  if a == 17 then 1 else
  if a == 18 then 3 else
  if a == 33 then 4 else
  if a == 34 then 5 else
  if a == 65 then 6 else
  if a == 129 then 5 else
  if a == 320 then 7 else
  if a == 384 then 4 else
  0
def w7 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,7),(2,6),(4,4),(5,0),(6,1),(7,3),(8,2)} else
  if i = 1 then {(1,6),(2,5),(3,7),(4,2),(5,1),(6,3),(8,0)} else
  if i = 2 then {(0,7),(1,4),(3,3),(4,6),(5,2),(6,0),(7,1)} else
  if i = 3 then {(0,3),(2,2),(3,1),(5,7),(6,5),(7,0),(8,6)} else
  ∅
theorem ok7 : OK roots [(5, 10), (6, 17), (33, 384), (34, 129)] c7 w7 := Fast.ok_fast (by decide +kernel)
def c8 (a : ℕ) : Shade :=
  if a == 76 then 7 else
  if a == 112 then 6 else
  if a == 148 then 8 else
  if a == 168 then 0 else
  if a == 194 then 3 else
  if a == 259 then 8 else
  if a == 280 then 5 else
  if a == 292 then 2 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 9 then 1 else
  if a == 10 then 2 else
  if a == 17 then 3 else
  if a == 18 then 0 else
  if a == 33 then 4 else
  if a == 34 then 5 else
  if a == 65 then 5 else
  if a == 129 then 6 else
  if a == 320 then 4 else
  if a == 384 then 7 else
  0
def w8 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,7),(1,4),(2,3),(3,6),(4,2),(7,1),(8,0)} else
  if i = 1 then {(2,6),(3,3),(4,4),(5,7),(6,0),(7,2),(8,1)} else
  if i = 2 then {(1,6),(2,5),(4,7),(5,1),(6,2),(7,4),(8,3)} else
  if i = 3 then {(0,2),(1,7),(3,4),(4,1),(5,3),(7,5),(8,6)} else
  ∅
theorem ok8 : OK roots [(5, 18), (6, 9), (33, 320), (34, 65)] c8 w8 := Fast.ok_fast (by decide +kernel)
def c9 (a : ℕ) : Shade :=
  if a == 76 then 8 else
  if a == 112 then 7 else
  if a == 148 then 6 else
  if a == 168 then 0 else
  if a == 194 then 3 else
  if a == 259 then 8 else
  if a == 280 then 5 else
  if a == 292 then 2 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 9 then 1 else
  if a == 10 then 2 else
  if a == 17 then 3 else
  if a == 18 then 0 else
  if a == 33 then 4 else
  if a == 34 then 5 else
  if a == 65 then 6 else
  if a == 129 then 5 else
  if a == 320 then 4 else
  if a == 384 then 7 else
  0
def w9 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,7),(1,4),(2,3),(3,6),(5,1),(6,2),(8,0)} else
  if i = 1 then {(1,7),(2,4),(3,3),(5,6),(6,0),(7,2),(8,1)} else
  if i = 2 then {(0,2),(1,6),(2,5),(3,7),(4,1),(7,4),(8,3)} else
  if i = 3 then {(2,7),(3,4),(4,2),(5,3),(6,5),(7,1),(8,6)} else
  ∅
theorem ok9 : OK roots [(5, 18), (6, 9), (33, 320), (34, 129)] c9 w9 := Fast.ok_fast (by decide +kernel)
def c10 (a : ℕ) : Shade :=
  if a == 76 then 8 else
  if a == 112 then 6 else
  if a == 148 then 7 else
  if a == 168 then 0 else
  if a == 194 then 3 else
  if a == 259 then 8 else
  if a == 280 then 5 else
  if a == 292 then 2 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 9 then 1 else
  if a == 10 then 2 else
  if a == 17 then 3 else
  if a == 18 then 0 else
  if a == 33 then 4 else
  if a == 34 then 5 else
  if a == 65 then 5 else
  if a == 129 then 6 else
  if a == 320 then 7 else
  if a == 384 then 4 else
  0
def w10 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,7),(2,3),(3,6),(4,4),(5,1),(7,2),(8,0)} else
  if i = 1 then {(1,6),(2,4),(3,3),(5,7),(6,2),(7,5),(8,1)} else
  if i = 2 then {(0,7),(2,6),(3,4),(4,2),(6,0),(7,1),(8,3)} else
  if i = 3 then {(0,2),(1,4),(2,5),(3,7),(4,1),(5,3),(8,6)} else
  ∅
theorem ok10 : OK roots [(5, 18), (6, 9), (33, 384), (34, 65)] c10 w10 := Fast.ok_fast (by decide +kernel)
def c11 (a : ℕ) : Shade :=
  if a == 76 then 8 else
  if a == 112 then 1 else
  if a == 148 then 7 else
  if a == 168 then 6 else
  if a == 194 then 3 else
  if a == 259 then 8 else
  if a == 280 then 5 else
  if a == 292 then 2 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 9 then 1 else
  if a == 10 then 2 else
  if a == 17 then 3 else
  if a == 18 then 0 else
  if a == 33 then 4 else
  if a == 34 then 5 else
  if a == 65 then 6 else
  if a == 129 then 5 else
  if a == 320 then 7 else
  if a == 384 then 4 else
  0
def w11 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,2),(2,6),(3,3),(4,4),(5,7),(6,5),(8,0)} else
  if i = 1 then {(1,4),(2,3),(3,7),(4,6),(5,0),(7,2),(8,1)} else
  if i = 2 then {(0,7),(1,6),(2,4),(3,0),(6,2),(7,1),(8,3)} else
  if i = 3 then {(1,7),(2,5),(3,4),(4,2),(5,3),(6,0),(8,6)} else
  ∅
theorem ok11 : OK roots [(5, 18), (6, 9), (33, 384), (34, 129)] c11 w11 := Fast.ok_fast (by decide +kernel)
def c12 (a : ℕ) : Shade :=
  if a == 76 then 6 else
  if a == 112 then 7 else
  if a == 148 then 8 else
  if a == 168 then 1 else
  if a == 194 then 2 else
  if a == 259 then 8 else
  if a == 280 then 5 else
  if a == 292 then 3 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 9 then 2 else
  if a == 10 then 3 else
  if a == 17 then 1 else
  if a == 18 then 0 else
  if a == 33 then 4 else
  if a == 34 then 5 else
  if a == 65 then 5 else
  if a == 129 then 6 else
  if a == 320 then 4 else
  if a == 384 then 7 else
  0
def w12 : Fin 4 → Board := fun i =>
  if i = 0 then {(0,7),(1,6),(2,5),(4,4),(5,0),(7,3),(8,2)} else
  if i = 1 then {(1,7),(2,4),(3,0),(4,2),(5,6),(6,3),(8,1)} else
  if i = 2 then {(0,3),(2,7),(3,4),(4,6),(5,2),(6,0),(7,5)} else
  if i = 3 then {(1,4),(2,2),(3,7),(4,3),(6,1),(7,0),(8,6)} else
  ∅
theorem ok12 : OK roots [(5, 18), (6, 17), (33, 320), (34, 65)] c12 w12 := Fast.ok_fast (by decide +kernel)
def c13 (a : ℕ) : Shade :=
  if a == 76 then 8 else
  if a == 112 then 7 else
  if a == 148 then 6 else
  if a == 168 then 0 else
  if a == 194 then 2 else
  if a == 259 then 8 else
  if a == 280 then 5 else
  if a == 292 then 3 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 9 then 2 else
  if a == 10 then 3 else
  if a == 17 then 1 else
  if a == 18 then 0 else
  if a == 33 then 4 else
  if a == 34 then 5 else
  if a == 65 then 6 else
  if a == 129 then 5 else
  if a == 320 then 4 else
  if a == 384 then 7 else
  0
def w13 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,7),(2,4),(3,6),(4,2),(5,1),(7,3),(8,0)} else
  if i = 1 then {(0,7),(1,6),(2,5),(3,4),(5,2),(6,3),(8,1)} else
  if i = 2 then {(1,4),(2,7),(3,1),(4,3),(5,6),(6,0),(8,2)} else
  if i = 3 then {(0,3),(2,2),(3,7),(4,4),(6,5),(7,1),(8,6)} else
  ∅
theorem ok13 : OK roots [(5, 18), (6, 17), (33, 320), (34, 129)] c13 w13 := Fast.ok_fast (by decide +kernel)
def c14 (a : ℕ) : Shade :=
  if a == 76 then 8 else
  if a == 112 then 6 else
  if a == 148 then 7 else
  if a == 168 then 1 else
  if a == 194 then 2 else
  if a == 259 then 8 else
  if a == 280 then 5 else
  if a == 292 then 3 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 9 then 2 else
  if a == 10 then 3 else
  if a == 17 then 1 else
  if a == 18 then 0 else
  if a == 33 then 4 else
  if a == 34 then 5 else
  if a == 65 then 5 else
  if a == 129 then 6 else
  if a == 320 then 7 else
  if a == 384 then 4 else
  0
def w14 : Fin 4 → Board := fun i =>
  if i = 0 then {(1,4),(2,6),(3,7),(4,2),(5,0),(7,3),(8,1)} else
  if i = 1 then {(0,3),(2,4),(3,6),(5,7),(6,0),(7,5),(8,2)} else
  if i = 2 then {(0,7),(1,6),(2,2),(3,4),(4,3),(6,1),(8,0)} else
  if i = 3 then {(1,7),(2,5),(3,0),(4,4),(5,2),(6,3),(8,6)} else
  ∅
theorem ok14 : OK roots [(5, 18), (6, 17), (33, 384), (34, 65)] c14 w14 := Fast.ok_fast (by decide +kernel)
def c15 (a : ℕ) : Shade :=
  if a == 76 then 4 else
  if a == 112 then 8 else
  if a == 148 then 7 else
  if a == 168 then 6 else
  if a == 194 then 2 else
  if a == 259 then 8 else
  if a == 280 then 5 else
  if a == 292 then 3 else
  if a == 5 then 0 else
  if a == 6 then 1 else
  if a == 9 then 2 else
  if a == 10 then 3 else
  if a == 17 then 1 else
  if a == 18 then 0 else
  if a == 33 then 4 else
  if a == 34 then 5 else
  if a == 65 then 6 else
  if a == 129 then 5 else
  if a == 320 then 7 else
  if a == 384 then 4 else
  0
def w15 : Fin 4 → Board := fun i =>
  if i = 0 then {(2,5),(3,7),(4,6),(5,2),(6,1),(7,3),(8,0)} else
  if i = 1 then {(0,3),(1,6),(4,4),(5,7),(6,0),(7,1),(8,2)} else
  if i = 2 then {(0,7),(1,4),(2,6),(3,0),(4,2),(5,1),(6,3)} else
  if i = 3 then {(1,7),(2,2),(3,1),(4,3),(5,0),(6,5),(8,6)} else
  ∅
theorem ok15 : OK roots [(5, 18), (6, 17), (33, 384), (34, 129)] c15 w15 := Fast.ok_fast (by decide +kernel)
theorem solved : Universal roots := by
  apply universal (gs := groups) (by decide +kernel)
  intro B h
  rw [show paths groups = [[(5, 10), (6, 9), (33, 320), (34, 65)], [(5, 10), (6, 9), (33, 320), (34, 129)], [(5, 10), (6, 9), (33, 384), (34, 65)], [(5, 10), (6, 9), (33, 384), (34, 129)], [(5, 10), (6, 17), (33, 320), (34, 65)], [(5, 10), (6, 17), (33, 320), (34, 129)], [(5, 10), (6, 17), (33, 384), (34, 65)], [(5, 10), (6, 17), (33, 384), (34, 129)], [(5, 18), (6, 9), (33, 320), (34, 65)], [(5, 18), (6, 9), (33, 320), (34, 129)], [(5, 18), (6, 9), (33, 384), (34, 65)], [(5, 18), (6, 9), (33, 384), (34, 129)], [(5, 18), (6, 17), (33, 320), (34, 65)], [(5, 18), (6, 17), (33, 320), (34, 129)], [(5, 18), (6, 17), (33, 384), (34, 65)], [(5, 18), (6, 17), (33, 384), (34, 129)]] by decide +kernel] at h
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
end EFL13M33Three.QuadNine.Fork7.PoolY0823

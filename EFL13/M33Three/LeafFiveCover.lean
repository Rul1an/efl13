module
public import EFL13.M33Three.LeafFiveState
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf.Five
open EFL13Geometry EFL13Completion EFLFan Finset EFL13M33Three.Outside.Regular.Walk
structure Cases (T : Goal) : Prop where
  s01010101 : T (0,1) (0,1) (0,1) (0,1)
  s01010102 : T (0,1) (0,1) (0,1) (0,2)
  s01010112 : T (0,1) (0,1) (0,1) (1,2)
  s01010123 : T (0,1) (0,1) (0,1) (2,3)
  s01010202 : T (0,1) (0,1) (0,2) (0,2)
  s01010203 : T (0,1) (0,1) (0,2) (0,3)
  s01010212 : T (0,1) (0,1) (0,2) (1,2)
  s01010213 : T (0,1) (0,1) (0,2) (1,3)
  s01010223 : T (0,1) (0,1) (0,2) (2,3)
  s01010234 : T (0,1) (0,1) (0,2) (3,4)
  s01011212 : T (0,1) (0,1) (1,2) (1,2)
  s01011213 : T (0,1) (0,1) (1,2) (1,3)
  s01011223 : T (0,1) (0,1) (1,2) (2,3)
  s01011234 : T (0,1) (0,1) (1,2) (3,4)
  s01012323 : T (0,1) (0,1) (2,3) (2,3)
  s01012324 : T (0,1) (0,1) (2,3) (2,4)
  s01012345 : T (0,1) (0,1) (2,3) (4,5)
  s01020304 : T (0,1) (0,2) (0,3) (0,4)
  s01020312 : T (0,1) (0,2) (0,3) (1,2)
  s01020314 : T (0,1) (0,2) (0,3) (1,4)
  s01020345 : T (0,1) (0,2) (0,3) (4,5)
  s01021212 : T (0,1) (0,2) (1,2) (1,2)
  s01021213 : T (0,1) (0,2) (1,2) (1,3)
  s01021234 : T (0,1) (0,2) (1,2) (3,4)
  s01021313 : T (0,1) (0,2) (1,3) (1,3)
  s01021314 : T (0,1) (0,2) (1,3) (1,4)
  s01021323 : T (0,1) (0,2) (1,3) (2,3)
  s01021324 : T (0,1) (0,2) (1,3) (2,4)
  s01021334 : T (0,1) (0,2) (1,3) (3,4)
  s01021345 : T (0,1) (0,2) (1,3) (4,5)
  s01023434 : T (0,1) (0,2) (3,4) (3,4)
  s01023435 : T (0,1) (0,2) (3,4) (3,5)
  s01121212 : T (0,1) (1,2) (1,2) (1,2)
  s01121213 : T (0,1) (1,2) (1,2) (1,3)
  s01121223 : T (0,1) (1,2) (1,2) (2,3)
  s01121234 : T (0,1) (1,2) (1,2) (3,4)
  s01121314 : T (0,1) (1,2) (1,3) (1,4)
  s01121323 : T (0,1) (1,2) (1,3) (2,3)
  s01121324 : T (0,1) (1,2) (1,3) (2,4)
  s01121345 : T (0,1) (1,2) (1,3) (4,5)
  s01122323 : T (0,1) (1,2) (2,3) (2,3)
  s01122324 : T (0,1) (1,2) (2,3) (2,4)
  s01122334 : T (0,1) (1,2) (2,3) (3,4)
  s01122345 : T (0,1) (1,2) (2,3) (4,5)
  s01123434 : T (0,1) (1,2) (3,4) (3,4)
  s01123435 : T (0,1) (1,2) (3,4) (3,5)
  s01232323 : T (0,1) (2,3) (2,3) (2,3)
  s01232324 : T (0,1) (2,3) (2,3) (2,4)
  s01232345 : T (0,1) (2,3) (2,3) (4,5)
  s01232425 : T (0,1) (2,3) (2,4) (2,5)
  s01232434 : T (0,1) (2,3) (2,4) (3,4)
  s01232435 : T (0,1) (2,3) (2,4) (3,5)
  s12121212 : T (1,2) (1,2) (1,2) (1,2)
  s12121213 : T (1,2) (1,2) (1,2) (1,3)
  s12121234 : T (1,2) (1,2) (1,2) (3,4)
  s12121313 : T (1,2) (1,2) (1,3) (1,3)
  s12121314 : T (1,2) (1,2) (1,3) (1,4)
  s12121323 : T (1,2) (1,2) (1,3) (2,3)
  s12121324 : T (1,2) (1,2) (1,3) (2,4)
  s12121334 : T (1,2) (1,2) (1,3) (3,4)
  s12121345 : T (1,2) (1,2) (1,3) (4,5)
  s12123434 : T (1,2) (1,2) (3,4) (3,4)
  s12123435 : T (1,2) (1,2) (3,4) (3,5)
  s12131415 : T (1,2) (1,3) (1,4) (1,5)
  s12131423 : T (1,2) (1,3) (1,4) (2,3)
  s12131425 : T (1,2) (1,3) (1,4) (2,5)
  s12132345 : T (1,2) (1,3) (2,3) (4,5)
  s12132434 : T (1,2) (1,3) (2,4) (3,4)
  s12132435 : T (1,2) (1,3) (2,4) (3,5)

private def f013245 (i : C) : C := if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 3 else if i = 3 then 2 else if i = 4 then 4 else 5
private theorem injf013245 : Function.Injective f013245 := by
  exact show ∀ i j : C, f013245 i = f013245 j → i = j by decide

private def f014235 (i : C) : C := if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 4 else if i = 3 then 2 else if i = 4 then 3 else 5
private theorem injf014235 : Function.Injective f014235 := by
  exact show ∀ i j : C, f014235 i = f014235 j → i = j by decide

private def f015234 (i : C) : C := if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 5 else if i = 3 then 2 else if i = 4 then 3 else 4
private theorem injf015234 : Function.Injective f015234 := by
  exact show ∀ i j : C, f015234 i = f015234 j → i = j by decide

private def f012435 (i : C) : C := if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 2 else if i = 3 then 4 else if i = 4 then 3 else 5
private theorem injf012435 : Function.Injective f012435 := by
  exact show ∀ i j : C, f012435 i = f012435 j → i = j by decide

private def f012534 (i : C) : C := if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 2 else if i = 3 then 5 else if i = 4 then 3 else 4
private theorem injf012534 : Function.Injective f012534 := by
  exact show ∀ i j : C, f012534 i = f012534 j → i = j by decide

private def f013425 (i : C) : C := if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 3 else if i = 3 then 4 else if i = 4 then 2 else 5
private theorem injf013425 : Function.Injective f013425 := by
  exact show ∀ i j : C, f013425 i = f013425 j → i = j by decide

private def f013524 (i : C) : C := if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 3 else if i = 3 then 5 else if i = 4 then 2 else 4
private theorem injf013524 : Function.Injective f013524 := by
  exact show ∀ i j : C, f013524 i = f013524 j → i = j by decide

private def f014523 (i : C) : C := if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 4 else if i = 3 then 5 else if i = 4 then 2 else 3
private theorem injf014523 : Function.Injective f014523 := by
  exact show ∀ i j : C, f014523 i = f014523 j → i = j by decide

private def f012354 (i : C) : C := if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 2 else if i = 3 then 3 else if i = 4 then 5 else 4
private theorem injf012354 : Function.Injective f012354 := by
  exact show ∀ i j : C, f012354 i = f012354 j → i = j by decide

private def f012453 (i : C) : C := if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 2 else if i = 3 then 4 else if i = 4 then 5 else 3
private theorem injf012453 : Function.Injective f012453 := by
  exact show ∀ i j : C, f012453 i = f012453 j → i = j by decide

private def f013254 (i : C) : C := if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 3 else if i = 3 then 2 else if i = 4 then 5 else 4
private theorem injf013254 : Function.Injective f013254 := by
  exact show ∀ i j : C, f013254 i = f013254 j → i = j by decide

private def f021345 (i : C) : C := if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 1 else if i = 3 then 3 else if i = 4 then 4 else 5
private theorem injf021345 : Function.Injective f021345 := by
  exact show ∀ i j : C, f021345 i = f021345 j → i = j by decide

private def f031245 (i : C) : C := if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 1 else if i = 3 then 2 else if i = 4 then 4 else 5
private theorem injf031245 : Function.Injective f031245 := by
  exact show ∀ i j : C, f031245 i = f031245 j → i = j by decide

private def f023145 (i : C) : C := if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 3 else if i = 3 then 1 else if i = 4 then 4 else 5
private theorem injf023145 : Function.Injective f023145 := by
  exact show ∀ i j : C, f023145 i = f023145 j → i = j by decide

private def f021354 (i : C) : C := if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 1 else if i = 3 then 3 else if i = 4 then 5 else 4
private theorem injf021354 : Function.Injective f021354 := by
  exact show ∀ i j : C, f021354 i = f021354 j → i = j by decide

private def f031254 (i : C) : C := if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 1 else if i = 3 then 2 else if i = 4 then 5 else 4
private theorem injf031254 : Function.Injective f031254 := by
  exact show ∀ i j : C, f031254 i = f031254 j → i = j by decide

private def f021435 (i : C) : C := if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 1 else if i = 3 then 4 else if i = 4 then 3 else 5
private theorem injf021435 : Function.Injective f021435 := by
  exact show ∀ i j : C, f021435 i = f021435 j → i = j by decide

private def f021534 (i : C) : C := if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 1 else if i = 3 then 5 else if i = 4 then 3 else 4
private theorem injf021534 : Function.Injective f021534 := by
  exact show ∀ i j : C, f021534 i = f021534 j → i = j by decide

private def f041235 (i : C) : C := if i = 0 then 0 else if i = 1 then 4 else if i = 2 then 1 else if i = 3 then 2 else if i = 4 then 3 else 5
private theorem injf041235 : Function.Injective f041235 := by
  exact show ∀ i j : C, f041235 i = f041235 j → i = j by decide

private def f041523 (i : C) : C := if i = 0 then 0 else if i = 1 then 4 else if i = 2 then 1 else if i = 3 then 5 else if i = 4 then 2 else 3
private theorem injf041523 : Function.Injective f041523 := by
  exact show ∀ i j : C, f041523 i = f041523 j → i = j by decide

private def f051423 (i : C) : C := if i = 0 then 0 else if i = 1 then 5 else if i = 2 then 1 else if i = 3 then 4 else if i = 4 then 2 else 3
private theorem injf051423 : Function.Injective f051423 := by
  exact show ∀ i j : C, f051423 i = f051423 j → i = j by decide

private def f015423 (i : C) : C := if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 5 else if i = 3 then 4 else if i = 4 then 2 else 3
private theorem injf015423 : Function.Injective f015423 := by
  exact show ∀ i j : C, f015423 i = f015423 j → i = j by decide

private def f051234 (i : C) : C := if i = 0 then 0 else if i = 1 then 5 else if i = 2 then 1 else if i = 3 then 2 else if i = 4 then 3 else 4
private theorem injf051234 : Function.Injective f051234 := by
  exact show ∀ i j : C, f051234 i = f051234 j → i = j by decide

private def f034125 (i : C) : C := if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 4 else if i = 3 then 1 else if i = 4 then 2 else 5
private theorem injf034125 : Function.Injective f034125 := by
  exact show ∀ i j : C, f034125 i = f034125 j → i = j by decide

private def f043125 (i : C) : C := if i = 0 then 0 else if i = 1 then 4 else if i = 2 then 3 else if i = 3 then 1 else if i = 4 then 2 else 5
private theorem injf043125 : Function.Injective f043125 := by
  exact show ∀ i j : C, f043125 i = f043125 j → i = j by decide

private def f042135 (i : C) : C := if i = 0 then 0 else if i = 1 then 4 else if i = 2 then 2 else if i = 3 then 1 else if i = 4 then 3 else 5
private theorem injf042135 : Function.Injective f042135 := by
  exact show ∀ i j : C, f042135 i = f042135 j → i = j by decide

private def f024135 (i : C) : C := if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 4 else if i = 3 then 1 else if i = 4 then 3 else 5
private theorem injf024135 : Function.Injective f024135 := by
  exact show ∀ i j : C, f024135 i = f024135 j → i = j by decide

private def f021453 (i : C) : C := if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 1 else if i = 3 then 4 else if i = 4 then 5 else 3
private theorem injf021453 : Function.Injective f021453 := by
  exact show ∀ i j : C, f021453 i = f021453 j → i = j by decide

private def f045123 (i : C) : C := if i = 0 then 0 else if i = 1 then 4 else if i = 2 then 5 else if i = 3 then 1 else if i = 4 then 2 else 3
private theorem injf045123 : Function.Injective f045123 := by
  exact show ∀ i j : C, f045123 i = f045123 j → i = j by decide

private def f054123 (i : C) : C := if i = 0 then 0 else if i = 1 then 5 else if i = 2 then 4 else if i = 3 then 1 else if i = 4 then 2 else 3
private theorem injf054123 : Function.Injective f054123 := by
  exact show ∀ i j : C, f054123 i = f054123 j → i = j by decide

private def f031425 (i : C) : C := if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 1 else if i = 3 then 4 else if i = 4 then 2 else 5
private theorem injf031425 : Function.Injective f031425 := by
  exact show ∀ i j : C, f031425 i = f031425 j → i = j by decide

private def f031524 (i : C) : C := if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 1 else if i = 3 then 5 else if i = 4 then 2 else 4
private theorem injf031524 : Function.Injective f031524 := by
  exact show ∀ i j : C, f031524 i = f031524 j → i = j by decide

private def f034512 (i : C) : C := if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 4 else if i = 3 then 5 else if i = 4 then 1 else 2
private theorem injf034512 : Function.Injective f034512 := by
  exact show ∀ i j : C, f034512 i = f034512 j → i = j by decide

private def f043512 (i : C) : C := if i = 0 then 0 else if i = 1 then 4 else if i = 2 then 3 else if i = 3 then 5 else if i = 4 then 1 else 2
private theorem injf043512 : Function.Injective f043512 := by
  exact show ∀ i j : C, f043512 i = f043512 j → i = j by decide

private def f025134 (i : C) : C := if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 5 else if i = 3 then 1 else if i = 4 then 3 else 4
private theorem injf025134 : Function.Injective f025134 := by
  exact show ∀ i j : C, f025134 i = f025134 j → i = j by decide

private def f035124 (i : C) : C := if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 5 else if i = 3 then 1 else if i = 4 then 2 else 4
private theorem injf035124 : Function.Injective f035124 := by
  exact show ∀ i j : C, f035124 i = f035124 j → i = j by decide

variable {T : Goal}
set_option maxHeartbeats 1500000

private theorem s010101 (h : Cases T) : State T (0,1) (0,1) (0,1) (0,0) :=
  extend
    (start h.s01010101)
    (start h.s01010102)
    (State.rename (start h.s01010102) f013245 injf013245 rfl)
    (State.rename (start h.s01010102) f014235 injf014235 rfl)
    (State.rename (start h.s01010102) f015234 injf015234 rfl)
    (start h.s01010112)
    (State.rename (start h.s01010112) f013245 injf013245 rfl)
    (State.rename (start h.s01010112) f014235 injf014235 rfl)
    (State.rename (start h.s01010112) f015234 injf015234 rfl)
    (start h.s01010123)
    (State.rename (start h.s01010123) f012435 injf012435 rfl)
    (State.rename (start h.s01010123) f012534 injf012534 rfl)
    (State.rename (start h.s01010123) f013425 injf013425 rfl)
    (State.rename (start h.s01010123) f013524 injf013524 rfl)
    (State.rename (start h.s01010123) f014523 injf014523 rfl)

private theorem s010102 (h : Cases T) : State T (0,1) (0,1) (0,2) (0,0) :=
  extend
    (State.r (start h.s01010102))
    (start h.s01010202)
    (start h.s01010203)
    (State.rename (start h.s01010203) f012435 injf012435 rfl)
    (State.rename (start h.s01010203) f012534 injf012534 rfl)
    (start h.s01010212)
    (start h.s01010213)
    (State.rename (start h.s01010213) f012435 injf012435 rfl)
    (State.rename (start h.s01010213) f012534 injf012534 rfl)
    (start h.s01010223)
    (State.rename (start h.s01010223) f012435 injf012435 rfl)
    (State.rename (start h.s01010223) f012534 injf012534 rfl)
    (start h.s01010234)
    (State.rename (start h.s01010234) f012354 injf012354 rfl)
    (State.rename (start h.s01010234) f012453 injf012453 rfl)

private theorem s010112 (h : Cases T) : State T (0,1) (0,1) (1,2) (0,0) :=
  extend
    (State.r (start h.s01010112))
    (State.r (start h.s01010212))
    (State.r (State.rename (start h.s01010213) f013245 injf013245 rfl))
    (State.r (State.rename (start h.s01010213) f014235 injf014235 rfl))
    (State.r (State.rename (start h.s01010213) f015234 injf015234 rfl))
    (start h.s01011212)
    (start h.s01011213)
    (State.rename (start h.s01011213) f012435 injf012435 rfl)
    (State.rename (start h.s01011213) f012534 injf012534 rfl)
    (start h.s01011223)
    (State.rename (start h.s01011223) f012435 injf012435 rfl)
    (State.rename (start h.s01011223) f012534 injf012534 rfl)
    (start h.s01011234)
    (State.rename (start h.s01011234) f012354 injf012354 rfl)
    (State.rename (start h.s01011234) f012453 injf012453 rfl)

private theorem s010123 (h : Cases T) : State T (0,1) (0,1) (2,3) (0,0) :=
  extend
    (State.r (start h.s01010123))
    (State.r (start h.s01010223))
    (State.r (State.rename (start h.s01010223) f013245 injf013245 rfl))
    (State.r (State.rename (start h.s01010234) f014235 injf014235 rfl))
    (State.r (State.rename (start h.s01010234) f015234 injf015234 rfl))
    (State.r (start h.s01011223))
    (State.r (State.rename (start h.s01011223) f013245 injf013245 rfl))
    (State.r (State.rename (start h.s01011234) f014235 injf014235 rfl))
    (State.r (State.rename (start h.s01011234) f015234 injf015234 rfl))
    (start h.s01012323)
    (start h.s01012324)
    (State.rename (start h.s01012324) f012354 injf012354 rfl)
    (State.rename (start h.s01012324) f013245 injf013245 rfl)
    (State.rename (start h.s01012324) f013254 injf013254 rfl)
    (start h.s01012345)

private theorem s010203 (h : Cases T) : State T (0,1) (0,2) (0,3) (0,0) :=
  extend
    (State.r (State.m (start h.s01010203)))
    (State.r (State.l (State.m (State.rename (start h.s01010203) f021345 injf021345 rfl))))
    (State.m (State.r (State.l (State.m (State.rename (start h.s01010203) f031245 injf031245 rfl)))))
    (start h.s01020304)
    (State.rename (start h.s01020304) f012354 injf012354 rfl)
    (start h.s01020312)
    (State.m (State.rename (start h.s01020312) f013245 injf013245 rfl))
    (start h.s01020314)
    (State.rename (start h.s01020314) f012354 injf012354 rfl)
    (State.l (State.m (State.rename (start h.s01020312) f023145 injf023145 rfl)))
    (State.l (State.rename (start h.s01020314) f021345 injf021345 rfl))
    (State.l (State.rename (start h.s01020314) f021354 injf021354 rfl))
    (State.m (State.l (State.rename (start h.s01020314) f031245 injf031245 rfl)))
    (State.m (State.l (State.rename (start h.s01020314) f031254 injf031254 rfl)))
    (start h.s01020345)

private theorem s010212 (h : Cases T) : State T (0,1) (0,2) (1,2) (0,0) :=
  extend
    (State.r (State.m (start h.s01010212)))
    (State.r (State.l (State.m (State.rename (start h.s01010212) f021345 injf021345 rfl))))
    (State.r (start h.s01020312))
    (State.r (State.rename (start h.s01020312) f012435 injf012435 rfl))
    (State.r (State.rename (start h.s01020312) f012534 injf012534 rfl))
    (start h.s01021212)
    (start h.s01021213)
    (State.rename (start h.s01021213) f012435 injf012435 rfl)
    (State.rename (start h.s01021213) f012534 injf012534 rfl)
    (State.l (State.rename (start h.s01021213) f021345 injf021345 rfl))
    (State.l (State.rename (start h.s01021213) f021435 injf021435 rfl))
    (State.l (State.rename (start h.s01021213) f021534 injf021534 rfl))
    (start h.s01021234)
    (State.rename (start h.s01021234) f012354 injf012354 rfl)
    (State.rename (start h.s01021234) f012453 injf012453 rfl)

private theorem s010213 (h : Cases T) : State T (0,1) (0,2) (1,3) (0,0) :=
  extend
    (State.r (State.m (start h.s01010213)))
    (State.r (State.l (State.m (State.rename (start h.s01010223) f021345 injf021345 rfl))))
    (State.r (State.m (State.rename (start h.s01020312) f013245 injf013245 rfl)))
    (State.r (State.rename (start h.s01020314) f012435 injf012435 rfl))
    (State.r (State.rename (start h.s01020314) f012534 injf012534 rfl))
    (State.r (start h.s01021213))
    (start h.s01021313)
    (start h.s01021314)
    (State.rename (start h.s01021314) f012354 injf012354 rfl)
    (start h.s01021323)
    (start h.s01021324)
    (State.rename (start h.s01021324) f012354 injf012354 rfl)
    (start h.s01021334)
    (State.rename (start h.s01021334) f012354 injf012354 rfl)
    (start h.s01021345)

private theorem s010234 (h : Cases T) : State T (0,1) (0,2) (3,4) (0,0) :=
  extend
    (State.r (State.m (start h.s01010234)))
    (State.r (State.l (State.m (State.rename (start h.s01010234) f021345 injf021345 rfl))))
    (State.r (State.m (State.l (State.rename (start h.s01020314) f031245 injf031245 rfl))))
    (State.r (State.m (State.l (State.rename (start h.s01020314) f041235 injf041235 rfl))))
    (State.r (State.rename (start h.s01020345) f012534 injf012534 rfl))
    (State.r (start h.s01021234))
    (State.r (start h.s01021334))
    (State.r (State.rename (start h.s01021334) f012435 injf012435 rfl))
    (State.r (State.rename (start h.s01021345) f012534 injf012534 rfl))
    (State.r (State.l (State.rename (start h.s01021334) f021345 injf021345 rfl)))
    (State.r (State.l (State.rename (start h.s01021334) f021435 injf021435 rfl)))
    (State.r (State.l (State.rename (start h.s01021345) f021534 injf021534 rfl)))
    (start h.s01023434)
    (start h.s01023435)
    (State.rename (start h.s01023435) f012435 injf012435 rfl)

private theorem s011212 (h : Cases T) : State T (0,1) (1,2) (1,2) (0,0) :=
  extend
    (State.r (State.m (start h.s01011212)))
    (State.r (State.m (start h.s01021212)))
    (State.r (State.m (State.rename (start h.s01021313) f013245 injf013245 rfl)))
    (State.r (State.m (State.rename (start h.s01021313) f014235 injf014235 rfl)))
    (State.r (State.m (State.rename (start h.s01021313) f015234 injf015234 rfl)))
    (start h.s01121212)
    (start h.s01121213)
    (State.rename (start h.s01121213) f012435 injf012435 rfl)
    (State.rename (start h.s01121213) f012534 injf012534 rfl)
    (start h.s01121223)
    (State.rename (start h.s01121223) f012435 injf012435 rfl)
    (State.rename (start h.s01121223) f012534 injf012534 rfl)
    (start h.s01121234)
    (State.rename (start h.s01121234) f012354 injf012354 rfl)
    (State.rename (start h.s01121234) f012453 injf012453 rfl)

private theorem s011213 (h : Cases T) : State T (0,1) (1,2) (1,3) (0,0) :=
  extend
    (State.r (State.m (start h.s01011213)))
    (State.r (State.m (start h.s01021213)))
    (State.r (State.m (State.r (State.rename (start h.s01021213) f013245 injf013245 rfl))))
    (State.r (State.m (State.rename (start h.s01021314) f014235 injf014235 rfl)))
    (State.r (State.m (State.rename (start h.s01021314) f015234 injf015234 rfl)))
    (State.r (start h.s01121213))
    (State.m (State.r (State.rename (start h.s01121213) f013245 injf013245 rfl)))
    (start h.s01121314)
    (State.rename (start h.s01121314) f012354 injf012354 rfl)
    (start h.s01121323)
    (start h.s01121324)
    (State.rename (start h.s01121324) f012354 injf012354 rfl)
    (State.m (State.rename (start h.s01121324) f013245 injf013245 rfl))
    (State.m (State.rename (start h.s01121324) f013254 injf013254 rfl))
    (start h.s01121345)

private theorem s011223 (h : Cases T) : State T (0,1) (1,2) (2,3) (0,0) :=
  extend
    (State.r (State.m (start h.s01011223)))
    (State.r (State.m (State.l (State.rename (start h.s01021213) f021345 injf021345 rfl))))
    (State.r (State.m (State.rename (start h.s01021323) f013245 injf013245 rfl)))
    (State.r (State.m (State.rename (start h.s01021334) f014235 injf014235 rfl)))
    (State.r (State.m (State.rename (start h.s01021334) f015234 injf015234 rfl)))
    (State.r (start h.s01121223))
    (State.r (start h.s01121323))
    (State.r (State.rename (start h.s01121324) f012435 injf012435 rfl))
    (State.r (State.rename (start h.s01121324) f012534 injf012534 rfl))
    (start h.s01122323)
    (start h.s01122324)
    (State.rename (start h.s01122324) f012354 injf012354 rfl)
    (start h.s01122334)
    (State.rename (start h.s01122334) f012354 injf012354 rfl)
    (start h.s01122345)

private theorem s011234 (h : Cases T) : State T (0,1) (1,2) (3,4) (0,0) :=
  extend
    (State.r (State.m (start h.s01011234)))
    (State.r (State.m (start h.s01021234)))
    (State.r (State.m (State.rename (start h.s01021324) f013245 injf013245 rfl)))
    (State.r (State.m (State.rename (start h.s01021324) f014235 injf014235 rfl)))
    (State.r (State.m (State.rename (start h.s01021345) f015234 injf015234 rfl)))
    (State.r (start h.s01121234))
    (State.r (State.m (State.rename (start h.s01121324) f013245 injf013245 rfl)))
    (State.r (State.m (State.rename (start h.s01121324) f014235 injf014235 rfl)))
    (State.r (State.rename (start h.s01121345) f012534 injf012534 rfl))
    (State.r (start h.s01122334))
    (State.r (State.rename (start h.s01122334) f012435 injf012435 rfl))
    (State.r (State.rename (start h.s01122345) f012534 injf012534 rfl))
    (start h.s01123434)
    (start h.s01123435)
    (State.rename (start h.s01123435) f012435 injf012435 rfl)

private theorem s012323 (h : Cases T) : State T (0,1) (2,3) (2,3) (0,0) :=
  extend
    (State.r (State.m (start h.s01012323)))
    (State.r (State.m (State.l (State.rename (start h.s01021313) f021345 injf021345 rfl))))
    (State.r (State.m (State.l (State.rename (start h.s01021313) f031245 injf031245 rfl))))
    (State.r (State.m (State.rename (start h.s01023434) f014235 injf014235 rfl)))
    (State.r (State.m (State.rename (start h.s01023434) f015234 injf015234 rfl)))
    (State.r (State.m (start h.s01122323)))
    (State.r (State.m (State.rename (start h.s01122323) f013245 injf013245 rfl)))
    (State.r (State.m (State.rename (start h.s01123434) f014235 injf014235 rfl)))
    (State.r (State.m (State.rename (start h.s01123434) f015234 injf015234 rfl)))
    (start h.s01232323)
    (start h.s01232324)
    (State.rename (start h.s01232324) f012354 injf012354 rfl)
    (State.rename (start h.s01232324) f013245 injf013245 rfl)
    (State.rename (start h.s01232324) f013254 injf013254 rfl)
    (start h.s01232345)

private theorem s012324 (h : Cases T) : State T (0,1) (2,3) (2,4) (0,0) :=
  extend
    (State.r (State.m (start h.s01012324)))
    (State.r (State.m (State.l (State.rename (start h.s01021314) f021345 injf021345 rfl))))
    (State.r (State.m (State.l (State.rename (start h.s01021334) f031245 injf031245 rfl))))
    (State.r (State.m (State.r (State.l (State.rename (start h.s01021334) f041235 injf041235 rfl)))))
    (State.r (State.m (State.rename (start h.s01023435) f015234 injf015234 rfl)))
    (State.r (State.m (start h.s01122324)))
    (State.r (State.m (State.rename (start h.s01122334) f013245 injf013245 rfl)))
    (State.r (State.m (State.r (State.rename (start h.s01122334) f014235 injf014235 rfl))))
    (State.r (State.m (State.rename (start h.s01123435) f015234 injf015234 rfl)))
    (State.r (start h.s01232324))
    (State.m (State.r (State.rename (start h.s01232324) f012435 injf012435 rfl)))
    (start h.s01232425)
    (start h.s01232434)
    (start h.s01232435)
    (State.m (State.rename (start h.s01232435) f012435 injf012435 rfl))

private theorem s012345 (h : Cases T) : State T (0,1) (2,3) (4,5) (0,0) :=
  extend
    (State.r (State.m (start h.s01012345)))
    (State.r (State.m (State.l (State.rename (start h.s01021345) f021345 injf021345 rfl))))
    (State.r (State.m (State.l (State.rename (start h.s01021345) f031245 injf031245 rfl))))
    (State.r (State.m (State.r (State.l (State.rename (start h.s01021345) f041523 injf041523 rfl)))))
    (State.r (State.m (State.r (State.l (State.rename (start h.s01021345) f051423 injf051423 rfl)))))
    (State.r (State.m (start h.s01122345)))
    (State.r (State.m (State.rename (start h.s01122345) f013245 injf013245 rfl)))
    (State.r (State.m (State.r (State.rename (start h.s01122345) f014523 injf014523 rfl))))
    (State.r (State.m (State.r (State.rename (start h.s01122345) f015423 injf015423 rfl))))
    (State.r (start h.s01232345))
    (State.r (State.m (State.rename (start h.s01232435) f012435 injf012435 rfl)))
    (State.r (State.m (State.rename (start h.s01232435) f012534 injf012534 rfl)))
    (State.r (State.m (State.rename (start h.s01232435) f013425 injf013425 rfl)))
    (State.r (State.m (State.rename (start h.s01232435) f013524 injf013524 rfl)))
    (State.m (State.r (State.rename (start h.s01232345) f014523 injf014523 rfl)))

private theorem s121212 (h : Cases T) : State T (1,2) (1,2) (1,2) (0,0) :=
  extend
    (State.r (State.m (State.l (start h.s01121212))))
    (State.r (State.m (State.l (State.rename (start h.s01121212) f021345 injf021345 rfl))))
    (State.r (State.m (State.l (State.rename (start h.s01232323) f031245 injf031245 rfl))))
    (State.r (State.m (State.l (State.rename (start h.s01232323) f041235 injf041235 rfl))))
    (State.r (State.m (State.l (State.rename (start h.s01232323) f051234 injf051234 rfl))))
    (start h.s12121212)
    (start h.s12121213)
    (State.rename (start h.s12121213) f012435 injf012435 rfl)
    (State.rename (start h.s12121213) f012534 injf012534 rfl)
    (State.rename (start h.s12121213) f021345 injf021345 rfl)
    (State.rename (start h.s12121213) f021435 injf021435 rfl)
    (State.rename (start h.s12121213) f021534 injf021534 rfl)
    (start h.s12121234)
    (State.rename (start h.s12121234) f012354 injf012354 rfl)
    (State.rename (start h.s12121234) f012453 injf012453 rfl)

private theorem s121213 (h : Cases T) : State T (1,2) (1,2) (1,3) (0,0) :=
  extend
    (State.r (State.m (State.l (start h.s01121213))))
    (State.r (State.m (State.l (State.rename (start h.s01121223) f021345 injf021345 rfl))))
    (State.r (State.m (State.r (State.l (State.m (State.rename (start h.s01122323) f031245 injf031245 rfl))))))
    (State.r (State.m (State.l (State.rename (start h.s01232324) f041235 injf041235 rfl))))
    (State.r (State.m (State.l (State.rename (start h.s01232324) f051234 injf051234 rfl))))
    (State.r (start h.s12121213))
    (start h.s12121313)
    (start h.s12121314)
    (State.rename (start h.s12121314) f012354 injf012354 rfl)
    (start h.s12121323)
    (start h.s12121324)
    (State.rename (start h.s12121324) f012354 injf012354 rfl)
    (start h.s12121334)
    (State.rename (start h.s12121334) f012354 injf012354 rfl)
    (start h.s12121345)

private theorem s121234 (h : Cases T) : State T (1,2) (1,2) (3,4) (0,0) :=
  extend
    (State.r (State.m (State.l (start h.s01121234))))
    (State.r (State.m (State.l (State.rename (start h.s01121234) f021345 injf021345 rfl))))
    (State.r (State.m (State.r (State.l (State.m (State.rename (start h.s01123434) f034125 injf034125 rfl))))))
    (State.r (State.m (State.r (State.l (State.m (State.rename (start h.s01123434) f043125 injf043125 rfl))))))
    (State.r (State.m (State.l (State.rename (start h.s01232345) f051234 injf051234 rfl))))
    (State.r (start h.s12121234))
    (State.r (start h.s12121334))
    (State.r (State.rename (start h.s12121334) f012435 injf012435 rfl))
    (State.r (State.rename (start h.s12121345) f012534 injf012534 rfl))
    (State.r (State.rename (start h.s12121334) f021345 injf021345 rfl))
    (State.r (State.rename (start h.s12121334) f021435 injf021435 rfl))
    (State.r (State.rename (start h.s12121345) f021534 injf021534 rfl))
    (start h.s12123434)
    (start h.s12123435)
    (State.rename (start h.s12123435) f012435 injf012435 rfl)

private theorem s121314 (h : Cases T) : State T (1,2) (1,3) (1,4) (0,0) :=
  extend
    (State.r (State.m (State.l (start h.s01121314))))
    (State.r (State.m (State.l (State.rename (start h.s01122324) f021345 injf021345 rfl))))
    (State.r (State.m (State.l (State.m (State.rename (start h.s01122324) f031245 injf031245 rfl)))))
    (State.r (State.m (State.r (State.l (State.m (State.rename (start h.s01122324) f041235 injf041235 rfl))))))
    (State.r (State.m (State.l (State.rename (start h.s01232425) f051234 injf051234 rfl))))
    (State.r (State.m (start h.s12121314)))
    (State.r (State.l (State.m (State.rename (start h.s12121314) f013245 injf013245 rfl))))
    (State.m (State.r (State.l (State.m (State.rename (start h.s12121314) f014235 injf014235 rfl)))))
    (start h.s12131415)
    (start h.s12131423)
    (State.m (State.rename (start h.s12131423) f012435 injf012435 rfl))
    (start h.s12131425)
    (State.l (State.m (State.rename (start h.s12131423) f013425 injf013425 rfl)))
    (State.l (State.rename (start h.s12131425) f013245 injf013245 rfl))
    (State.m (State.l (State.rename (start h.s12131425) f014235 injf014235 rfl)))

private theorem s121323 (h : Cases T) : State T (1,2) (1,3) (2,3) (0,0) :=
  extend
    (State.r (State.m (State.l (start h.s01121323))))
    (State.r (State.m (State.r (State.l (State.rename (start h.s01121323) f021345 injf021345 rfl)))))
    (State.r (State.m (State.l (State.m (State.r (State.rename (start h.s01121323) f031245 injf031245 rfl))))))
    (State.r (State.m (State.l (State.rename (start h.s01232434) f041235 injf041235 rfl))))
    (State.r (State.m (State.l (State.rename (start h.s01232434) f051234 injf051234 rfl))))
    (State.r (State.m (start h.s12121323)))
    (State.r (State.l (State.m (State.rename (start h.s12121323) f013245 injf013245 rfl))))
    (State.r (start h.s12131423))
    (State.r (State.rename (start h.s12131423) f012354 injf012354 rfl))
    (State.m (State.r (State.l (State.m (State.rename (start h.s12121323) f023145 injf023145 rfl)))))
    (State.m (State.r (State.rename (start h.s12131423) f021345 injf021345 rfl)))
    (State.m (State.r (State.rename (start h.s12131423) f021354 injf021354 rfl)))
    (State.l (State.m (State.r (State.rename (start h.s12131423) f031245 injf031245 rfl))))
    (State.l (State.m (State.r (State.rename (start h.s12131423) f031254 injf031254 rfl))))
    (start h.s12132345)

private theorem s121324 (h : Cases T) : State T (1,2) (1,3) (2,4) (0,0) :=
  extend
    (State.r (State.m (State.l (start h.s01121324))))
    (State.r (State.m (State.r (State.l (State.rename (start h.s01121324) f021435 injf021435 rfl)))))
    (State.r (State.m (State.l (State.m (State.rename (start h.s01122334) f031245 injf031245 rfl)))))
    (State.r (State.m (State.r (State.l (State.m (State.rename (start h.s01122334) f042135 injf042135 rfl))))))
    (State.r (State.m (State.l (State.rename (start h.s01232435) f051234 injf051234 rfl))))
    (State.r (State.m (start h.s12121324)))
    (State.r (State.l (State.m (State.rename (start h.s12121334) f013245 injf013245 rfl))))
    (State.r (State.m (State.rename (start h.s12131423) f012435 injf012435 rfl)))
    (State.r (State.rename (start h.s12131425) f012354 injf012354 rfl))
    (State.r (State.m (State.r (State.rename (start h.s12131423) f021345 injf021345 rfl))))
    (State.m (State.r (State.l (State.m (State.rename (start h.s12121334) f024135 injf024135 rfl)))))
    (State.m (State.r (State.rename (start h.s12131425) f021453 injf021453 rfl)))
    (start h.s12132434)
    (start h.s12132435)
    (State.m (State.rename (start h.s12132435) f021435 injf021435 rfl))

private theorem s121345 (h : Cases T) : State T (1,2) (1,3) (4,5) (0,0) :=
  extend
    (State.r (State.m (State.l (start h.s01121345))))
    (State.r (State.m (State.l (State.rename (start h.s01122345) f021345 injf021345 rfl))))
    (State.r (State.m (State.l (State.m (State.rename (start h.s01122345) f031245 injf031245 rfl)))))
    (State.r (State.m (State.r (State.l (State.m (State.rename (start h.s01123435) f045123 injf045123 rfl))))))
    (State.r (State.m (State.r (State.l (State.m (State.rename (start h.s01123435) f054123 injf054123 rfl))))))
    (State.r (State.m (start h.s12121345)))
    (State.r (State.l (State.m (State.rename (start h.s12121345) f013245 injf013245 rfl))))
    (State.r (State.m (State.l (State.rename (start h.s12131425) f014235 injf014235 rfl))))
    (State.r (State.m (State.l (State.rename (start h.s12131425) f015234 injf015234 rfl))))
    (State.r (start h.s12132345))
    (State.r (State.m (State.rename (start h.s12132435) f021435 injf021435 rfl)))
    (State.r (State.m (State.rename (start h.s12132435) f021534 injf021534 rfl)))
    (State.r (State.l (State.m (State.rename (start h.s12132435) f031425 injf031425 rfl))))
    (State.r (State.l (State.m (State.rename (start h.s12132435) f031524 injf031524 rfl))))
    (State.m (State.r (State.l (State.m (State.rename (start h.s12123435) f045123 injf045123 rfl)))))

private theorem s0101 (h : Cases T) : State T (0,1) (0,1) (0,0) (0,0) :=
  extend
    (State.r (s010101 h))
    (State.r (s010102 h))
    (State.r (State.rename (s010102 h) f013245 injf013245 rfl))
    (State.r (State.rename (s010102 h) f014235 injf014235 rfl))
    (State.r (State.rename (s010102 h) f015234 injf015234 rfl))
    (State.r (s010112 h))
    (State.r (State.rename (s010112 h) f013245 injf013245 rfl))
    (State.r (State.rename (s010112 h) f014235 injf014235 rfl))
    (State.r (State.rename (s010112 h) f015234 injf015234 rfl))
    (State.r (s010123 h))
    (State.r (State.rename (s010123 h) f012435 injf012435 rfl))
    (State.r (State.rename (s010123 h) f012534 injf012534 rfl))
    (State.r (State.rename (s010123 h) f013425 injf013425 rfl))
    (State.r (State.rename (s010123 h) f013524 injf013524 rfl))
    (State.r (State.rename (s010123 h) f014523 injf014523 rfl))

private theorem s0102 (h : Cases T) : State T (0,1) (0,2) (0,0) (0,0) :=
  extend
    (State.r (State.m (s010102 h)))
    (State.r (State.l (State.m (State.rename (s010102 h) f021345 injf021345 rfl))))
    (State.r (s010203 h))
    (State.r (State.rename (s010203 h) f012435 injf012435 rfl))
    (State.r (State.rename (s010203 h) f012534 injf012534 rfl))
    (State.r (s010212 h))
    (State.r (s010213 h))
    (State.r (State.rename (s010213 h) f012435 injf012435 rfl))
    (State.r (State.rename (s010213 h) f012534 injf012534 rfl))
    (State.r (State.l (State.rename (s010213 h) f021345 injf021345 rfl)))
    (State.r (State.l (State.rename (s010213 h) f021435 injf021435 rfl)))
    (State.r (State.l (State.rename (s010213 h) f021534 injf021534 rfl)))
    (State.r (s010234 h))
    (State.r (State.rename (s010234 h) f012354 injf012354 rfl))
    (State.r (State.rename (s010234 h) f012453 injf012453 rfl))

private theorem s0112 (h : Cases T) : State T (0,1) (1,2) (0,0) (0,0) :=
  extend
    (State.r (State.m (s010112 h)))
    (State.r (State.m (s010212 h)))
    (State.r (State.m (State.rename (s010213 h) f013245 injf013245 rfl)))
    (State.r (State.m (State.rename (s010213 h) f014235 injf014235 rfl)))
    (State.r (State.m (State.rename (s010213 h) f015234 injf015234 rfl)))
    (State.r (s011212 h))
    (State.r (s011213 h))
    (State.r (State.rename (s011213 h) f012435 injf012435 rfl))
    (State.r (State.rename (s011213 h) f012534 injf012534 rfl))
    (State.r (s011223 h))
    (State.r (State.rename (s011223 h) f012435 injf012435 rfl))
    (State.r (State.rename (s011223 h) f012534 injf012534 rfl))
    (State.r (s011234 h))
    (State.r (State.rename (s011234 h) f012354 injf012354 rfl))
    (State.r (State.rename (s011234 h) f012453 injf012453 rfl))

private theorem s0123 (h : Cases T) : State T (0,1) (2,3) (0,0) (0,0) :=
  extend
    (State.r (State.m (s010123 h)))
    (State.r (State.m (State.l (State.rename (s010213 h) f021345 injf021345 rfl))))
    (State.r (State.m (State.l (State.rename (s010213 h) f031245 injf031245 rfl))))
    (State.r (State.m (State.rename (s010234 h) f014235 injf014235 rfl)))
    (State.r (State.m (State.rename (s010234 h) f015234 injf015234 rfl)))
    (State.r (State.m (s011223 h)))
    (State.r (State.m (State.rename (s011223 h) f013245 injf013245 rfl)))
    (State.r (State.m (State.rename (s011234 h) f014235 injf014235 rfl)))
    (State.r (State.m (State.rename (s011234 h) f015234 injf015234 rfl)))
    (State.r (s012323 h))
    (State.r (s012324 h))
    (State.r (State.rename (s012324 h) f012354 injf012354 rfl))
    (State.r (State.rename (s012324 h) f013245 injf013245 rfl))
    (State.r (State.rename (s012324 h) f013254 injf013254 rfl))
    (State.r (s012345 h))

private theorem s1212 (h : Cases T) : State T (1,2) (1,2) (0,0) (0,0) :=
  extend
    (State.r (State.m (State.l (s011212 h))))
    (State.r (State.m (State.l (State.rename (s011212 h) f021345 injf021345 rfl))))
    (State.r (State.m (State.l (State.rename (s012323 h) f031245 injf031245 rfl))))
    (State.r (State.m (State.l (State.rename (s012323 h) f041235 injf041235 rfl))))
    (State.r (State.m (State.l (State.rename (s012323 h) f051234 injf051234 rfl))))
    (State.r (s121212 h))
    (State.r (s121213 h))
    (State.r (State.rename (s121213 h) f012435 injf012435 rfl))
    (State.r (State.rename (s121213 h) f012534 injf012534 rfl))
    (State.r (State.rename (s121213 h) f021345 injf021345 rfl))
    (State.r (State.rename (s121213 h) f021435 injf021435 rfl))
    (State.r (State.rename (s121213 h) f021534 injf021534 rfl))
    (State.r (s121234 h))
    (State.r (State.rename (s121234 h) f012354 injf012354 rfl))
    (State.r (State.rename (s121234 h) f012453 injf012453 rfl))

private theorem s1213 (h : Cases T) : State T (1,2) (1,3) (0,0) (0,0) :=
  extend
    (State.r (State.m (State.l (s011213 h))))
    (State.r (State.m (State.l (State.rename (s011223 h) f021345 injf021345 rfl))))
    (State.r (State.m (State.l (State.m (State.rename (s011223 h) f031245 injf031245 rfl)))))
    (State.r (State.m (State.l (State.rename (s012324 h) f041235 injf041235 rfl))))
    (State.r (State.m (State.l (State.rename (s012324 h) f051234 injf051234 rfl))))
    (State.r (State.m (s121213 h)))
    (State.r (State.l (State.m (State.rename (s121213 h) f013245 injf013245 rfl))))
    (State.r (s121314 h))
    (State.r (State.rename (s121314 h) f012354 injf012354 rfl))
    (State.r (s121323 h))
    (State.r (s121324 h))
    (State.r (State.rename (s121324 h) f012354 injf012354 rfl))
    (State.r (State.l (State.rename (s121324 h) f013245 injf013245 rfl)))
    (State.r (State.l (State.rename (s121324 h) f013254 injf013254 rfl)))
    (State.r (s121345 h))

private theorem s1234 (h : Cases T) : State T (1,2) (3,4) (0,0) (0,0) :=
  extend
    (State.r (State.m (State.l (s011234 h))))
    (State.r (State.m (State.l (State.rename (s011234 h) f021345 injf021345 rfl))))
    (State.r (State.m (State.l (State.m (State.rename (s011234 h) f034125 injf034125 rfl)))))
    (State.r (State.m (State.l (State.m (State.rename (s011234 h) f043125 injf043125 rfl)))))
    (State.r (State.m (State.l (State.rename (s012345 h) f051234 injf051234 rfl))))
    (State.r (State.m (s121234 h)))
    (State.r (State.m (State.l (State.rename (s121324 h) f013245 injf013245 rfl))))
    (State.r (State.m (State.l (State.rename (s121324 h) f014235 injf014235 rfl))))
    (State.r (State.m (State.rename (s121345 h) f012534 injf012534 rfl)))
    (State.r (State.m (State.l (State.rename (s121324 h) f023145 injf023145 rfl))))
    (State.r (State.m (State.l (State.rename (s121324 h) f024135 injf024135 rfl))))
    (State.r (State.m (State.rename (s121345 h) f021534 injf021534 rfl)))
    (State.r (State.l (State.m (State.rename (s121234 h) f034125 injf034125 rfl))))
    (State.r (State.l (State.m (State.rename (s121345 h) f034512 injf034512 rfl))))
    (State.r (State.l (State.m (State.rename (s121345 h) f043512 injf043512 rfl))))

private theorem s01 (h : Cases T) : State T (0,1) (0,0) (0,0) (0,0) :=
  extend
    (State.r (State.m (s0101 h)))
    (State.r (State.m (s0102 h)))
    (State.r (State.m (State.rename (s0102 h) f013245 injf013245 rfl)))
    (State.r (State.m (State.rename (s0102 h) f014235 injf014235 rfl)))
    (State.r (State.m (State.rename (s0102 h) f015234 injf015234 rfl)))
    (State.r (State.m (s0112 h)))
    (State.r (State.m (State.rename (s0112 h) f013245 injf013245 rfl)))
    (State.r (State.m (State.rename (s0112 h) f014235 injf014235 rfl)))
    (State.r (State.m (State.rename (s0112 h) f015234 injf015234 rfl)))
    (State.r (State.m (s0123 h)))
    (State.r (State.m (State.rename (s0123 h) f012435 injf012435 rfl)))
    (State.r (State.m (State.rename (s0123 h) f012534 injf012534 rfl)))
    (State.r (State.m (State.rename (s0123 h) f013425 injf013425 rfl)))
    (State.r (State.m (State.rename (s0123 h) f013524 injf013524 rfl)))
    (State.r (State.m (State.rename (s0123 h) f014523 injf014523 rfl)))

private theorem s12 (h : Cases T) : State T (1,2) (0,0) (0,0) (0,0) :=
  extend
    (State.r (State.m (State.l (s0112 h))))
    (State.r (State.m (State.l (State.rename (s0112 h) f021345 injf021345 rfl))))
    (State.r (State.m (State.l (State.rename (s0123 h) f031245 injf031245 rfl))))
    (State.r (State.m (State.l (State.rename (s0123 h) f041235 injf041235 rfl))))
    (State.r (State.m (State.l (State.rename (s0123 h) f051234 injf051234 rfl))))
    (State.r (State.m (s1212 h)))
    (State.r (State.m (s1213 h)))
    (State.r (State.m (State.rename (s1213 h) f012435 injf012435 rfl)))
    (State.r (State.m (State.rename (s1213 h) f012534 injf012534 rfl)))
    (State.r (State.m (State.rename (s1213 h) f021345 injf021345 rfl)))
    (State.r (State.m (State.rename (s1213 h) f021435 injf021435 rfl)))
    (State.r (State.m (State.rename (s1213 h) f021534 injf021534 rfl)))
    (State.r (State.m (s1234 h)))
    (State.r (State.m (State.rename (s1234 h) f012354 injf012354 rfl)))
    (State.r (State.m (State.rename (s1234 h) f012453 injf012453 rfl)))

private theorem s (h : Cases T) : State T (0,0) (0,0) (0,0) (0,0) :=
  extend
    (State.r (State.m (State.l (s01 h))))
    (State.r (State.m (State.l (State.rename (s01 h) f021345 injf021345 rfl))))
    (State.r (State.m (State.l (State.rename (s01 h) f031245 injf031245 rfl))))
    (State.r (State.m (State.l (State.rename (s01 h) f041235 injf041235 rfl))))
    (State.r (State.m (State.l (State.rename (s01 h) f051234 injf051234 rfl))))
    (State.r (State.m (State.l (s12 h))))
    (State.r (State.m (State.l (State.rename (s12 h) f013245 injf013245 rfl))))
    (State.r (State.m (State.l (State.rename (s12 h) f014235 injf014235 rfl))))
    (State.r (State.m (State.l (State.rename (s12 h) f015234 injf015234 rfl))))
    (State.r (State.m (State.l (State.rename (s12 h) f023145 injf023145 rfl))))
    (State.r (State.m (State.l (State.rename (s12 h) f024135 injf024135 rfl))))
    (State.r (State.m (State.l (State.rename (s12 h) f025134 injf025134 rfl))))
    (State.r (State.m (State.l (State.rename (s12 h) f034125 injf034125 rfl))))
    (State.r (State.m (State.l (State.rename (s12 h) f035124 injf035124 rfl))))
    (State.r (State.m (State.l (State.rename (s12 h) f045123 injf045123 rfl))))

theorem coverage (h : Cases T) (z : C) (J : Line) (F : P → Finset C)
    (size : J.card = 4) (small : ∀ p ∈ J, (F p).card ≤ 2) : Positioned T z J F :=
  position (s h) z J F size small
end EFL13M33Three.Outside.Regular.Leaf.Five

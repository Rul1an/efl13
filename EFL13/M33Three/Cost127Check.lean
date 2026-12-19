module
public import EFL13.M33Three.Cost127Route
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

open EFLMask

structure Move where
  ρ : Equiv.Perm Point
  b : List Nat

def accepted (k : Key) (extra : Bool) (m : Move) : Bool :=
  let ρ := m.ρ
  let c := k.list extra ρ
  mask ({ρ 0,ρ 1,ρ 2} : Line) == 7 &&
    mask ({ρ 3,ρ 4,ρ 5,ρ 6,ρ 7} : Line) == 248 &&
    mask ({ρ 8,ρ 9} : Line) == 768 && mask ({ρ 2} : Line) == 4 &&
    book.contains m.b && c.length == m.b.length &&
    c.all m.b.contains && m.b.all c.contains

theorem accepted_ok {k : Key} {extra : Bool} {m : Move} (ok : accepted k extra m = true) :
    k.Routed := by
  simp only [accepted,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,List.all_eq_true,and_assoc] at ok
  obtain ⟨nm,hm,lm,km,bookmem,len,ab,ba⟩ := ok
  exact ⟨extra,m.ρ,m.b,nm,hm,lm,km,bookmem,len,fun i => ⟨ab i,ba i⟩⟩

def common (k : Key) := {k with h := 0, l := 0}

theorem early {k : Key} {m : Move} (ok : accepted (common k) false m = true) : k.Routed :=
  accepted_ok (k:=k) (extra:=false) (m:=m) ok

def HS : List Point := [3,4,5,6,7]
def LS : List Point := [10,11,12]

def prefixOK (k : Key) : Bool := k.a != k.b && k.a != k.c && k.b != k.c &&
    k.i != k.a && k.i != k.b && k.j != k.a && k.j != k.c

def suffixOK (k : Key) : Bool := k.h != k.b && k.h != k.c &&
    (k.l != 10 || k.h != k.i) && (k.l != 11 || k.h != k.j)

abbrev Selector := Key → Option Move

def complete (pick : Selector) (k : Key) : Bool :=
  if !prefixOK k then true else
  match pick k with
  | some m => accepted k false m
  | none => HS.all fun h => LS.all fun l =>
      let w := {k with h := h, l := l}
      if !suffixOK w then true else
      match pick w with
      | some m => accepted w true m
      | none => false

def sectionOK (pick : Selector) (e a : Point) :=
  HS.all fun b => HS.all fun c => HS.all fun i => HS.all fun j =>
    complete pick ⟨e,a,b,c,i,j,0,0⟩
end EFL13M33Three.Outside.Regular.Cost127

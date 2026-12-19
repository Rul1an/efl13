module
public import EFL13.M33Three.LeafFourLoop
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}

structure TwoTwo (Q : Family) (a b u v : P) : Prop where
  ab : a ≠ b
  au : a ≠ u
  av : a ≠ v
  bu : b ≠ u
  bv : b ≠ v
  uv : u ≠ v
  da : degree Q a = 1
  db : degree Q b = 1
  du : degree Q u = 2
  dv : degree Q v = 2

variable {a b u v : P}
def four (a b u v : P) : Line := {a,b,u,v}
theorem TwoTwo.size (g : TwoTwo Q a b u v) : (four a b u v).card = 4 := by
  simp [four,g.ab,g.au,g.av,g.bu,g.bv,g.uv]
theorem TwoTwo.low (g : TwoTwo Q a b u v) (p) (hp : p ∈ four a b u v) :
    1 ≤ degree Q p := by
  simp only [four,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact g.da.ge
  · exact g.db.ge
  · rw [g.du]; decide
  rw [g.dv]; decide

def Layout (a b u v : P) (r s i j k l : C) (T : Line) (z : C) : Prop :=
  (T = {a,b} ∧ z = r) ∨ (T = {u,v} ∧ z = s) ∨ (T = {a,u} ∧ z = i) ∨
  (T = {a,v} ∧ z = j) ∨ (T = {b,v} ∧ z = k) ∨ (T = {b,u} ∧ z = l)

theorem layoutExists (r s i j k l : C) (T) (h : T ∈ inside Q (four a b u v)) :
    ∃ z, Layout a b u v r s i j k l T z := by
  obtain ⟨m,sub⟩ := mem_filter.mp h
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (mem_filter.mp m).2
  have hx := sub (show x ∈ ({x,y} : Line) by simp)
  have hy := sub (show y ∈ ({x,y} : Line) by simp)
  simp only [four,mem_insert,mem_singleton] at hx hy
  unfold Layout
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
    first | contradiction | (simp only [pair_comm y x]; grind)

set_option maxHeartbeats 800000 in
theorem layoutProper (g : TwoTwo Q a b u v) {r s i j k l t : C}
    (diff : i ≠ j ∧ j ≠ k ∧ k ≠ l ∧ i ≠ l ∧
      i ≠ r ∧ j ≠ r ∧ k ≠ r ∧ l ≠ r ∧ i ≠ s ∧ j ≠ s ∧ k ≠ s ∧ l ≠ s)
    (X Y : Line) (m : Layout a b u v r s i j k l X t) (n : Layout a b u v r s i j k l Y t)
    (p : P) (px : p ∈ X) (py : p ∈ Y) : X = Y := by
  obtain ⟨ab,au,av,bu,bv,uv,_⟩ := g
  unfold Layout at m n
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases n with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩ <;>
    first | rfl | (simp only [mem_insert,mem_singleton] at px py; grind)

end EFL13M33Three.Outside.Regular.Leaf

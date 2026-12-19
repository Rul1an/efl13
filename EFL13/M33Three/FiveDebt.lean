module
public import EFL13.M33Three.FiveLoad

@[expose] public section
namespace EFL13M33Three.TriFive
open Tri345 FourRepair EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular FiveBoard
variable {Q H : Family} {T A B C : Line} {a b c k x y z : Fin 13} {g : Line → Fin 13}

def safeMate (mate : Point → Point → Point) (W : Line) (m : Move) :=
  mate m.x m.i = m.x ∨ mate m.x m.i ∉ W

def diffMate (mate : Point → Point → Point) (m n : Move) :=
  mate m.x m.i = m.x ∨ mate n.x n.i = n.x ∨ mate n.x n.i ≠ mate m.x m.i

def Cost (mate : Point → Point → Point) (A B C : Line) (ms : List Move) :=
  ∀ y, load A B C y + debt mate y ms ≤ 4

theorem twoCharges {mate : Point → Point → Point} {m n : Move} (y : Point)
    (diff : diffMate mate m n) : debt mate y [m,n] ≤ 1 := by
  unfold diffMate at diff
  simp only [debt]
  split_ifs <;> grind

theorem chargeFour {mate : Point → Point → Point} {m n u v : Move}
    (sm : safeMate mate (A ∩ B ∩ C) m) (sn : safeMate mate (A ∩ B ∩ C) n)
    (first : diffMate mate m n) (last : diffMate mate u v) : Cost mate A B C [m,n,u,v] := by
  intro y
  have split : debt mate y [m,n,u,v] = debt mate y [m,n] + debt mate y [u,v] := by
    simp [debt,Nat.add_assoc]
  rw [split]
  have low := twoCharges y first
  have high := twoCharges y last
  by_cases all : y ∈ A ∩ B ∩ C
  · have zero {w : Move} (s : safeMate mate (A ∩ B ∩ C) w) :
        ¬(mate w.x w.i ≠ w.x ∧ mate w.x w.i = y) := by
      rintro ⟨ne,e⟩
      exact (s.resolve_left ne) (e.symm ▸ all)
    have h : debt mate y [m,n] = 0 := by simp [debt,zero sm,zero sn]
    simp only [mem_inter] at all
    simp [load,mark,all.1.1,all.1.2,all.2,h]
    omega
  have le : load A B C y ≤ 2 := by
    simp only [mem_inter] at all
    unfold load mark
    split_ifs <;> grind
  omega
end EFL13M33Three.TriFive

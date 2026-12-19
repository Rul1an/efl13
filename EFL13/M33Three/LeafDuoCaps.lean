module
public import EFL13.M33Three.LeafDuoPath
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Duo
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {x y z a b e p : P} {J U V : Line}

variable {u v w q : P}
theorem singleCap (lin : Linear Q) (sub : H ⊆ pairs Q) (two : degree Q p = 2)
    (m : ({p,u} : Line) ∈ H) : d (pairs Q \ H) p ≤ 7 := by
  have t := decrease lin sub p (by omega)
  have := lower (H:=H) p {u} (by intro i hi; rwa [mem_singleton.mp hi])
  rw [card_singleton] at this
  omega

theorem doubleCap (lin : Linear Q) (sub : H ⊆ pairs Q) (two : degree Q p = 2)
    (ne : u ≠ v) (m : ({p,u} : Line) ∈ H) (n : ({p,v} : Line) ∈ H) :
    d (pairs Q \ H) p ≤ 6 := by
  have t := decrease lin sub p (by omega)
  have h := lower (H:=H) p {u,v} (by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    grind only)
  rw [show ({u,v} : Line).card = 2 by simp [ne]] at h
  omega

theorem tripleCap (lin : Linear Q) (sub : H ⊆ pairs Q) (one : degree Q p = 1)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (m : ({p,u} : Line) ∈ H) (n : ({p,v} : Line) ∈ H) (o : ({p,w} : Line) ∈ H) :
    d (pairs Q \ H) p ≤ 7 := by
  have t := decrease lin sub p (by omega)
  have h := lower (H:=H) p {u,v,w} (by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    grind only)
  rw [show ({u,v,w} : Line).card = 3 by simp [uv,uw,vw]] at h
  omega

theorem otherCap (lin : Linear Q) (sub : H ⊆ pairs Q) (large : 3 ≤ degree Q p) :
    d (pairs Q \ H) p ≤ 6 := by
  have := decrease lin sub p (by omega)
  omega

theorem removed (m : ({p,q} : Line) ∈ pairs Q \ H) (edge : ({x,y} : Line) ∈ H) :
    ¬ adj x y p q := by
  have n := (mem_sdiff.mp m).2
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact n edge
  exact n (by rw [pair_comm]; exact edge)

theorem absent (m : ({p,q} : Line) ∈ pairs Q \ H) (edge : ¬ link Q x y) :
    ¬ adj x y p q := by
  have n : link Q p q := (mem_sdiff.mp m).1
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact edge n
  exact edge (Five.flip n)

end Duo
end EFL13M33Three.Outside.Regular.Leaf

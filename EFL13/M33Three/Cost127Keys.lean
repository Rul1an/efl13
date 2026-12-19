module
public import EFL13.M33Three.Cost127Route
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

def high (u : Point) : Prop := 3 ≤ u.val ∧ u.val ≤ 7
def Key.Valid (k : Key) : Prop :=
  (k.e = 6 ∨ k.e = 7) ∧ high k.a ∧ high k.b ∧ high k.c ∧ high k.i ∧ high k.j ∧
  high k.h ∧ (k.l = 10 ∨ k.l = 11 ∨ k.l = 12) ∧
  k.a ≠ k.b ∧ k.a ≠ k.c ∧ k.b ≠ k.c ∧ k.i ≠ k.a ∧ k.i ≠ k.b ∧ k.j ≠ k.a ∧ k.j ≠ k.c ∧
  k.h ≠ k.b ∧ k.h ≠ k.c ∧ (k.l = 10 → k.h ≠ k.i) ∧ (k.l = 11 → k.h ≠ k.j)

theorem clash {R : Family} (lin : Linear R) {p q r a b : Point}
    (m : ({p,q,a} : Line) ∈ R) (n : ({p,r,b} : Line) ∈ R)
    (pa : p ≠ a) (qr : q ≠ r) (rp : r ≠ p) (ra : r ≠ a) : a ≠ b := by
  rintro rfl
  have ne : ({p,q,a} : Line) ≠ {p,r,a} := by
    intro eq
    have mem : r ∈ ({p,q,a} : Line) := by rw [eq]; simp
    simp [rp,ra,Ne.symm qr] at mem
  exact pa (card_le_one.mp (lin _ m _ n ne) p (by simp) a (by simp))

set_option maxHeartbeats 900000 in
theorem valid_of_lines {R : Family} (lin : Linear R) (k : Key)
    (v : k.e = 6 ∨ k.e = 7)
    (a : high k.a) (b : high k.b) (c : high k.c) (i : high k.i) (j : high k.j) (h : high k.h)
    (l : k.l = 10 ∨ k.l = 11 ∨ k.l = 12)
    (aa : ({0,1,k.a} : Line) ∈ R) (bb : ({0,2,k.b} : Line) ∈ R)
    (cc : ({1,2,k.c} : Line) ∈ R)
    (ii : ({0,10,k.i} : Line) ∈ R) (jj : ({1,11,k.j} : Line) ∈ R)
    (hh : ({2,k.l,k.h} : Line) ∈ R) : k.Valid := by
  have swap {p q r : Point} (m : ({p,q,r} : Line) ∈ R) : ({q,p,r} : Line) ∈ R := by
    rwa [insert_comm]
  unfold high at a b c i j h
  have lv : k.l.val = 10 ∨ k.l.val = 11 ∨ k.l.val = 12 := by rcases l with e|e|e <;> rw [e] <;> decide
  have u0 : (0 : Point).val = 0 := rfl
  have u1 : (1 : Point).val = 1 := rfl
  have u2 : (2 : Point).val = 2 := rfl
  have u10 : (10 : Point).val = 10 := rfl
  have u11 : (11 : Point).val = 11 := rfl
  refine ⟨v,a,b,c,i,j,h,l,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply clash lin aa bb <;> (intro eq; have bad := congrArg Fin.val eq; omega)
  · apply clash lin (swap aa) cc <;> (intro eq; have bad := congrArg Fin.val eq; omega)
  · apply clash lin (swap bb) (swap cc) <;> (intro eq; have bad := congrArg Fin.val eq; omega)
  · apply clash lin ii aa <;> (intro eq; have bad := congrArg Fin.val eq; omega)
  · apply clash lin ii bb <;> (intro eq; have bad := congrArg Fin.val eq; omega)
  · apply clash lin jj (swap aa) <;> (intro eq; have bad := congrArg Fin.val eq; omega)
  · apply clash lin jj cc <;> (intro eq; have bad := congrArg Fin.val eq; omega)
  · apply clash lin hh (swap bb) <;> (intro eq; have bad := congrArg Fin.val eq; omega)
  · apply clash lin hh (swap cc) <;> (intro eq; have bad := congrArg Fin.val eq; omega)
  · intro e; rw [e] at hh
    apply clash lin (swap hh) (swap ii) <;> (intro eq; have bad := congrArg Fin.val eq; omega)
  · intro e; rw [e] at hh
    apply clash lin (swap hh) (swap jj) <;> (intro eq; have bad := congrArg Fin.val eq; omega)
end EFL13M33Three.Outside.Regular.Cost127

module
public import EFL13.M33Three.LeafDuoSelect
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Duo
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {x y z a b e p : P} {J U V : Line}

theorem covered (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (xy : x ≠ y) (dx : degree Q x = 1) (dy : degree Q y = 1)
    (size : J.card = 4) (two : ∀ p ∈ J, degree Q p = 2)
    (sz : ∀ T ∈ Q, 2 ≤ T.card) (rest : ∀ p ∉ insert x (insert y J), 3 ≤ degree Q p)
    (gap : ¬ link Q x y) (six : Six (tri Q)) : Colorable Q := by
  obtain ⟨U,hu,hy⟩ := Five.missing lin cov cap xy gap
  obtain ⟨ht,hx⟩ := mem_filter.mp hu
  obtain ⟨z,hz,a,ha,za,out⟩ := choosePair lin cov cap xy dx dy size two ht hx hy
  have az : a ≠ z := by rintro rfl; exact loop _ za
  have ma : a ∈ J.erase z := mem_erase.mpr ⟨az,ha⟩
  have n : ((J.erase z).erase a).card = 2 := by
    rw [card_erase_of_mem ma,card_erase_of_mem hz,size]
  obtain ⟨b,e,be,h⟩ := card_eq_two.mp n
  have mb : b ∈ (J.erase z).erase a := by rw [h]; simp
  have me : e ∈ (J.erase z).erase a := by rw [h]; simp
  simp only [mem_erase] at mb me
  have eq : J = {z,a,b,e} := by rw [← h,insert_erase ma,insert_erase hz]
  have dz := two z hz
  have da := two a ha
  have db := two b mb.2.2
  have de := two e me.2.2
  have dis : distinct x y z a b e := by unfold distinct; grind
  have both (p) (m : p ∈ J) (ne : p ≠ z) : link Q x p ∧ link Q y p :=
    ⟨outgoing lin cov cap dx ht hx (out p m ne),outgoing lin cov cap dy ht hy (out p m ne)⟩
  obtain ⟨xa,ya⟩ := both a ha az
  obtain ⟨xb,yb⟩ := both b mb.2.2 mb.2.1
  obtain ⟨xe,ye⟩ := both e me.2.2 me.2.1
  have sub : block x y z a b e ⊆ pairs Q := by
    intro T m
    simp only [block,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact za
    · exact xa
    · exact ya
    · exact xb
    · exact xe
    · exact ye
    · exact yb
  rw [eq] at rest
  exact finishBlock lin sz cap sub gap dis dx dy dz da db de rest six

end Duo
end EFL13M33Three.Outside.Regular.Leaf

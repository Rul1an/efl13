module
public import EFL13.M33Three.LeafDuoRow0
public import EFL13.M33Three.LeafDuoRow1
public import EFL13.M33Three.LeafDuoRow2
public import EFL13.M33Three.LeafDuoRow3
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Duo
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {x y z a b e p : P} {J U V : Line}

theorem unique (xy : x ≠ y) (dx : degree Q x = 1) (dy : degree Q y = 1)
    (size : ({a,b,z,e} : Line).card = 4)
    (da : degree Q a = 2) (db : degree Q b = 2) (dz : degree Q z = 2) (de : degree Q e = 2) :
    distinct x y a b z e := by
  have ha := card_insert_le a ({b,z,e} : Line)
  have hb := card_insert_le b ({z,e} : Line)
  have hz := card_insert_le z ({e} : Line)
  rw [card_singleton] at hz
  have na : a ∉ ({b,z,e} : Line) := by
    intro m; rw [insert_eq_of_mem m] at size; omega
  have nb : b ∉ ({z,e} : Line) := by
    intro m; have eq := congrArg Finset.card (insert_eq_of_mem m); omega
  have ne : z ≠ e := by
    rintro rfl
    have t : ({z,z} : Line).card = 1 := by simp
    omega
  simp only [mem_insert,mem_singleton,not_or] at na nb
  unfold distinct
  grind only

theorem dispatch (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (small : L.card = 2) (one : ∀ p ∈ L, degree Q p = 1)
    (size : J.card = 4) (two : ∀ p ∈ J, degree Q p = 2)
    (rest : ∀ p ∉ L ∪ J, 3 ≤ degree Q p)
    (six : Six (tri Q)) (found : Menu Q L J) : Colorable Q := by
  obtain ⟨x,y,a,b,z,e,rfl,rfl,chosen⟩ := found
  have xy : x ≠ y := by rintro rfl; simp at small
  have dx := one x (by simp)
  have dy := one y (by simp)
  have da := two a (by simp)
  have db := two b (by simp)
  have dz := two z (by simp)
  have de := two e (by simp)
  have diff := unique xy dx dy size da db dz de
  simp only [insert_union,singleton_union] at rest
  obtain ⟨hxy,hab,hya,hxe,h⟩ := chosen
  rcases h with ⟨m,n,r,s,t⟩|⟨m,n⟩|⟨m,n,r⟩|⟨m,n,r⟩
  · exact row0 lin sz cap diff dx dy da db dz de rest six hab m hya n hxy hxe r s t
  · exact row1 lin sz cap diff dx dy da db dz de rest six hab m hya n hxy hxe
  · exact row2 lin sz cap diff dx dy da db dz de rest six hab m hya n hxy hxe r
  · exact row3 lin sz cap diff dx dy da db dz de rest six hab m hya n hxy hxe r

theorem complete (cov : Covers Q) (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (xy : x ≠ y) (dx : degree Q x = 1) (dy : degree Q y = 1)
    (size : J.card = 4) (two : ∀ p ∈ J, degree Q p = 2)
    (rest : ∀ p ∉ insert x (insert y J), 3 ≤ degree Q p) (six : Six (tri Q)) : Colorable Q := by
  by_cases pair : link Q x y
  · have one (p) (hp : p ∈ ({x,y} : Line)) : degree Q p = 1 := by
      simp only [mem_insert,mem_singleton] at hp
      grind only
    refine dispatch lin sz cap (by simp [xy]) one size two
      (by simpa only [insert_union,singleton_union] using rest) six ?_
    obtain ⟨a,b,z,e,_,_,_,_,_,_,rfl⟩ := card_eq_four.mp size
    have da := two a (by simp)
    have db := two b (by simp)
    have dz := two z (by simp)
    have de := two e (by simp)
    exact menu Q lin cov cap x y a b z e dx dy da db dz de (unique xy dx dy size da db dz de) pair
  exact covered lin cov cap xy dx dy size two sz rest pair six

end Duo
end EFL13M33Three.Outside.Regular.Leaf

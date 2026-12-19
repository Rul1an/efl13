module
public import EFL13.M33Three.LeafDuoCount
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Duo
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {x y z a b e p : P} {J U V : Line}

open Sharp

def Boundary (Q : Family) :=
  count Q 3 = 11 → (∀ p, degree Q p ≤ 4) → apart Q → loss Q ≤ 2 →
  Six (tri Q) ∧ ∃ x y, x ≠ y ∧ degree Q x = 1 ∧ degree Q y = 1 ∧
    (∀ p, p ≠ x → p ≠ y → 2 ≤ degree Q p) ∧
    (((centres Q).card = 1 ∧ (weak Q).card = 3) ∨
     ((centres Q).card = 2 ∧ (weak Q).card = 4 ∧
       ∀ U ∈ tri Q, x ∈ U → y ∉ U))

theorem boundary (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (many : Pad.AtLeastTwo Q) (no : ¬ Colorable Q) : Boundary Q := by
  intro t top sep small
  have six := (Pad.sixOrDone lin sz cap t top sep small).resolve_right no
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (many t top sep)
  have lx := (mem_filter.mp hx).2
  have ly := (mem_filter.mp hy).2
  let L : Line := (univ.erase x).erase y
  have my : y ∈ (univ : Line).erase x := mem_erase.mpr ⟨xy.symm,mem_univ _⟩
  unfold loss at small
  rw [← sum_erase_add _ _ (mem_univ x),← sum_erase_add _ _ my] at small
  have dx : degree Q x = 1 := by omega
  have dy : degree Q y = 1 := by omega
  have zero : ∑ p ∈ L, (2 - degree Q p) = 0 := by unfold L; omega
  have low (p) (nx : p ≠ x) (ny : p ≠ y) : 2 ≤ degree Q p := by
    have := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp zero p
      (show p ∈ L by simp [L,nx,ny])
    omega
  refine ⟨six,x,y,xy,dx,dy,low,?_⟩
  have lim := twoMax sep t
  have cnt := twos xy dx dy low t top
  by_cases z : (centres Q).card = 0
  · exfalso
    apply no
    apply Five.degreeThree lin sz cap t.ge
    intro p
    have ne : degree Q p ≠ 4 := fun e => (card_pos.mpr
      (show (centres Q).Nonempty from ⟨p,mem_filter.mpr ⟨mem_univ _,e⟩⟩)).ne' z
    have := top p
    omega
  by_cases one : (centres Q).card = 1
  · exact Or.inl ⟨one,by omega⟩
  have c2 : (centres Q).card = 2 := by omega
  exact Or.inr ⟨c2,by omega,fun _ ht i j => no (joinedTwo lin sz cap t top sep xy dx dy low c2 ht i j)⟩

theorem restrictShort (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (rest : Outstanding Q → LargeLoss Q → Pad.AtLeastTwo Q → Boundary Q → Colorable Q) :
    Colorable Q := by
  apply Pad.restrictShort lin sz cap lo hi
  intro o m many
  by_contra no
  exact no (rest o m many (boundary lin sz cap many no))

end Duo
end EFL13M33Three.Outside.Regular.Leaf

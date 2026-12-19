module
public import EFL13.M33Three.LeafPadTable
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}

theorem soleZero (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ x, degree Q x ≤ 4) (sep : apart Q)
    (zero : degree Q p = 0) (low : ∀ x, x ≠ p → 2 ≤ degree Q x) : Colorable Q := by
  have loss2 : loss Q ≤ 2 := by
    unfold loss
    rw [← sum_erase_add _ _ (mem_univ p)]
    have eq : ∑ x ∈ univ.erase p, (2 - degree Q x) = 0 :=
      sum_eq_zero fun x h => Nat.sub_eq_zero_of_le (low x (mem_erase.mp h).1)
    rw [eq,zero]
  by_contra no
  obtain ⟨two,pl⟩ := limitZero lin sz cap t top sep zero loss2 no
  obtain ⟨L,M,s⟩ := layout lin sep two rfl pl top
  exact no (s.colour lin zero sz cap top t)

def sparse (Q : Family) := univ.filter (fun x => degree Q x ≤ 1)

theorem oneSparse (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ x, degree Q x ≤ 4) (sep : apart Q)
    (few : (sparse Q).card ≤ 1) : Colorable Q := by
  by_cases low : ∀ x, 2 ≤ degree Q x
  · exact fourThree lin sz cap t top sep low
  push Not at low
  obtain ⟨x,hx⟩ := low
  have m : x ∈ sparse Q := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have more (y) (ne : y ≠ x) : 2 ≤ degree Q y := by
    by_contra! h
    exact ne (card_le_one.mp few y (mem_filter.mpr ⟨mem_univ _,by omega⟩) x m)
  by_cases z : degree Q x = 0
  · exact soleZero lin sz cap t top sep z more
  exact Sharp.single lin sz cap t top sep (p:=x) (by omega) more

def AtLeastTwo (Q : Family) := count Q 3 = 11 → (∀ x, degree Q x ≤ 4) → apart Q →
    2 ≤ (sparse Q).card

theorem restrictShort (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (rest : Outstanding Q → LargeLoss Q → AtLeastTwo Q → Colorable Q) : Colorable Q := by
  apply nextCut lin sz cap lo hi
  intro o m
  by_contra no
  apply no
  refine rest o m ?_
  intro t top sep
  by_contra! h
  exact no (oneSparse lin sz cap t top sep (by omega))

end Pad
end EFL13M33Three.Outside.Regular.Leaf

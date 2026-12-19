module
public import EFL13.M33Three.LeafPentMatching
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
variable {x y z p : P} {U V W T D F : Line} {B S : Family} {f : Line → Line}

def balanced (Q : Family) :=
  ∃ c : Line → C, Paint (tri Q) c ∧ ∀ i, (zoneOf Q c i).card ≤ 6

theorem balancedOfNoPlane (lin : Linear Q) (t : count Q 3 = 11) (dx : degree Q x = 5)
    (g : narrow Q x) (no : ¬ ∃ F, Plane Q F ∧ x ∈ F) : balanced Q := by
  have b : (remStar Q x).card = 6 := by
    change (tri Q).card = 11 at t
    change (atPt (tri Q) x).card = 5 at dx
    rw [remStar,card_sdiff_of_subset (show atPt (tri Q) x ⊆ tri Q from filter_subset _ _),t,dx]
  obtain ⟨_,m⟩ := hallFive lin g dx b no
  exact paint m b (union_sdiff_of_subset (filter_subset _ _))

theorem equivalence (lin : Linear Q) (t : count Q 3 = 11) (dx : degree Q x = 5)
    (g : narrow Q x) :
    (Six (tri Q) ↔ balanced Q) ∧ (balanced Q ↔ ¬ ∃ F, Plane Q F ∧ x ∈ F) := by
  have a : Six (tri Q) → ¬ ∃ F, Plane Q F ∧ x ∈ F :=
    fun s ⟨_,h,_⟩ => impossible lin h s
  have b : balanced Q → Six (tri Q) := fun ⟨c,h,_⟩ => ⟨c,h⟩
  have k := balancedOfNoPlane lin t dx g
  exact ⟨⟨k ∘ a,b⟩,⟨a ∘ b,k⟩⟩

theorem balancedOrDone (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (t : count Q 3 = 11) (dx : degree Q x = 5) (g : narrow Q x) :
    balanced Q ∨ Colorable Q := by
  by_cases pl : ∃ F, Plane Q F ∧ x ∈ F
  · obtain ⟨_,h,m⟩ := pl
    exact .inr (done lin sz cap dx g h m)
  exact .inl (balancedOfNoPlane lin t dx g pl)

end Pent
end EFL13M33Three.Outside.Regular.Leaf

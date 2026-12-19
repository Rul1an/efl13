module
public import EFL13.M33Three.ReciprocalTwoBatchTwinSolve
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside

def emptyEntry : Prop :=
  ∀ (A B C : Family), Row firstTen A → Row firstTen B → Row firstTen C →
    A ⊆ net firstTen ∅ → B ⊆ net firstTen ∅ → C ⊆ net firstTen ∅ →
    A.card = 5 → B.card = 5 → C.card = 5 →
    ∃ g, Works firstTen ∅ g ∧ varied44 g A ∧
      (∃ L ∈ B, Rain60 g (B.erase L)) ∧ Rain60 g C

theorem pullEmpty {Y : Line} {A B C : Family} (p : emptyEntry) (ten : Y.card = 10)
    (ra : Row Y A) (rb : Row Y B) (rc : Row Y C)
    (sa : A ⊆ net Y ∅) (sb : B ⊆ net Y ∅) (sc : C ⊆ net Y ∅)
    (ha : A.card = 5) (hb : B.card = 5) (hc : C.card = 5) :
    ∃ g, Works Y ∅ g ∧ varied44 g A ∧
      (∃ L ∈ B, Rain60 g (B.erase L)) ∧ Rain60 g C := by
  obtain ⟨_,_,σ,y,_⟩ := start Y ∅ ten (by intro M m; simp at m) (by simp) rfl
  have zero : send σ ∅ = ∅ := by simp [send]
  have sub {X : Family} (v : X ⊆ net Y ∅) : send σ X ⊆ net (Y.map σ) (send σ ∅) := by
    intro N n
    obtain ⟨M,h,rfl⟩ := mem_image.mp n
    exact inNet_send σ (v h)
  unfold emptyEntry at p
  rw [← y,← zero] at p
  obtain ⟨g,w,x,⟨L,l,rain⟩,z⟩ := p _ _ _ (ra.sendTo σ) (rb.sendTo σ) (rc.sendTo σ)
    (sub sa) (sub sb) (sub sc) ((send_size σ A).trans ha) ((send_size σ B).trans hb)
    ((send_size σ C).trans hc)
  obtain ⟨M,m,rfl⟩ := mem_image.mp l
  refine ⟨_,pullWorks w,pullVaried x,⟨M,m,?_⟩,pullRain z⟩
  apply pullRain (σ := σ) (g := g)
  unfold send
  rw [image_erase (map_injective σ)]
  exact rain

end EFL13M33Three.QuadNine.Walk10

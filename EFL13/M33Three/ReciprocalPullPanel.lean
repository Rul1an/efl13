module
public import EFL13.M33Three.ReciprocalCentreEnd19
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10
open Outside EFL13Geometry EFL13Completion Finset

/-- Transport a single panel back along the labelling supplied by its stage. -/
theorem pullPanel {Y : Line} {D A B C : Family} {source : Layer} {s a b c : ℕ}
    (st : Stage s source) (p : Panel source a b c) (ten : Y.card = 10)
    (lin : Linear D) (tri : ∀ M ∈ D, M ⊆ Y ∧ M.card = 3)
    (ra : Row Y A) (rb : Row Y B) (rc : Row Y C)
    (sa : A ⊆ net Y D) (sb : B ⊆ net Y D) (sc : C ⊆ net Y D)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (hs : D.card = s) (ha : A.card = a) (hb : B.card = b) (hc : C.card = c) :
    ∃ g, Works Y D g ∧ Rain60 g A ∧ Rain60 g B ∧ Rain60 g C := by
  obtain ⟨r,m,σ,y,rep⟩ := st Y D ten lin tri hs
  have ls : Stripe3.Listed (send σ D) r := by
    unfold Stripe3.Listed send
    rw [image_image]
    exact rep
  have triples (M) (i : M ∈ send σ D) : M.card = 3 := by
    obtain ⟨N,n,rfl⟩ := mem_image.mp i
    rw [card_map,(tri _ n).2]
  have sub {X : Family} (v : X ⊆ net Y D) : send σ X ⊆ net (Y.map σ) (send σ D) := by
    intro N n
    obtain ⟨M,h,rfl⟩ := mem_image.mp n
    exact inNet_send σ (v h)
  have f := p r m
  unfold Entry at f
  rw [← y] at f
  obtain ⟨g,w,x,z,u⟩ := f _ _ _ _ ls triples (ra.sendTo σ) (rb.sendTo σ) (rc.sendTo σ)
    (sub sa) (sub sb) (sub sc) (send_apart σ ab) (send_apart σ ac) (send_apart σ bc)
    ((send_size σ A).trans ha) ((send_size σ B).trans hb) ((send_size σ C).trans hc)
  exact ⟨_,pullWorks w,pullRain x,pullRain z,pullRain u⟩

theorem emptyRow (Y : Line) : Row Y ∅ := by
  constructor <;> simp

end EFL13M33Three.QuadNine.Walk10

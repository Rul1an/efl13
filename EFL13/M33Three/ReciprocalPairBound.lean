module
public import EFL13.M33Three.ReciprocalRefinement
@[expose] public section

namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset Outside
open QuadNine (Works Shade)

theorem twoWordSolve {Y : Line} {D A B C : Family} (g f : Line → Shade)
    (wg : Works Y D g) (wf : Works Y D f) (gb : Rain60 g B) (gc : Rain60 g C)
    (fb : Rain60 f B) (fc : Rain60 f C) (ug : ((B ∪ C).image g).card ≤ 6)
    (uf : ((B ∪ C).image f).card ≤ 6) (ha : A.card = 4)
    (lim : ∀ i j : Shade, (A.filter (fun L => g L = i ∧ f L = j)).card ≤ 3) :
    ∃ h, Works Y D h ∧ Rain60 h B ∧ Rain60 h C ∧ Separates h A B C := by
  obtain ⟨L,l⟩ := card_pos.mp (show 0 < A.card by omega)
  by_cases diff : ∃ M ∈ A, g M ≠ g L
  · obtain ⟨M,m,ne⟩ := diff
    exact ⟨g,wg,gb,gc,sixSeparate g ug ⟨M,m,L,l,ne⟩⟩
  refine ⟨f,wf,fb,fc,sixSeparate f uf ?_⟩
  by_contra! same
  have sub : A ⊆ A.filter (fun M => g M = g L ∧ f M = f L) := by
    intro M m
    exact mem_filter.mpr ⟨m,Classical.byContradiction (fun ne => diff ⟨M,m,ne⟩),same M m L l⟩
  have := (card_le_card sub).trans (lim (g L) (f L))
  omega

theorem shareSix {B C : Family} (g : Line → Shade) (hb : B.card = 4) (hc : C.card = 3)
    (hit : ∃ i, i ∈ B.image g ∧ i ∈ C.image g) : ((B ∪ C).image g).card ≤ 6 := by
  obtain ⟨i,b,c⟩ := hit
  have pos := card_pos.mpr (show (B.image g ∩ C.image g).Nonempty from ⟨i,mem_inter.mpr ⟨b,c⟩⟩)
  have size := card_union_add_card_inter (B.image g) (C.image g)
  have lb : (B.image g).card ≤ B.card := card_image_le
  have lc : (C.image g).card ≤ C.card := card_image_le
  rw [image_union]
  omega

theorem rainSmall {B C : Family} (g : Line → Shade) (hb : B.card = 3) (hc : C.card = 3) :
    ((B ∪ C).image g).card ≤ 6 := by
  exact card_image_le.trans ((card_union_le B C).trans (by omega))

end EFL13M33Three.NineSplit

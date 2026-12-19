module
public import EFL13.M33Three.QuadNineMid
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 2600000
def taken (p : Lab) (u : Shade) (R : Finset Line) := insert u (R.image (middle p))
def free (Y : Line) (p : Lab) (u : Shade) (R : Finset Line) : Line :=
  (Y \ support R).filter (fun x => p x ∉ taken p u R)
def cells (p : Lab) (A : Line) : Board := A.image (fun x => (x,p x))

variable {F R : Finset Line} {L Y A B : Line} {p : Lab} {u : Shade}
theorem Row.capacity (h : Row Y R) (n : Y.card = 9)
    (lab : Set.InjOn p (↑Y : Set Point)) (u : Shade) :
    lo R.card ≤ (free Y p u R).card := by
  let Z := Y \ support R
  let bad := Z.filter (fun x => p x ∈ taken p u R)
  have cut : bad.card ≤ (taken p u R).card := by
    apply card_le_card_of_injOn p
    · exact fun _ m => (mem_filter.mp m).2
    · exact lab.mono fun _ m => (mem_sdiff.mp (mem_filter.mp m).1).1
  have t : (taken p u R).card ≤ R.card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
  have decomp : bad.card + (free Y p u R).card = Z.card :=
    card_filter_add_card_filter_not (s := Z) (fun x => p x ∈ taken p u R)
  have rem : Y.card - (support R).card ≤ Z.card := le_card_sdiff _ _
  rw [h.card] at rem
  unfold lo
  omega

theorem cells_points (p : Lab) (A : Line) :
    Set.InjOn Prod.fst (↑(cells p A) : Set Cell) := by
  intro z a w b eq
  obtain ⟨x,_,rfl⟩ := mem_image.mp a
  obtain ⟨y,_,rfl⟩ := mem_image.mp b
  rw [show x = y from eq]

theorem cells_shades (lab : Set.InjOn p (↑Y : Set Point)) (sub : A ⊆ Y) :
    Set.InjOn Prod.snd (↑(cells p A) : Set Cell) := by
  intro z a w b eq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp a
  obtain ⟨y,hy,rfl⟩ := mem_image.mp b
  rw [lab (sub hx) (sub hy) eq]

theorem cells_card (p : Lab) (A : Line) : (cells p A).card = A.card :=
  card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1

theorem cells_both (p : Lab) (A B : Line) : (cells p A ∪ cells p B).card = (A ∪ B).card := by
  rw [← cells_card p (A ∪ B)]
  unfold cells
  rw [image_union]

theorem Quad.validCell (S : Quad F L) (zero : (outer F L).card = 0)
    (lab : Set.InjOn p (↑(outside L) : Set Point)) {a : Point} (ha : a ∈ L)
    {z : Cell} (mem : z ∈ cells p (free (outside L) p u (pairsAt F L a))) :
    (a,z.1) ∈ E F L ∧ low z.2 ∉ cols F L (cyclic L p u) a ∪ cols F L (cyclic L p u) z.1 := by
  obtain ⟨x,m,rfl⟩ := mem_image.mp mem
  obtain ⟨k,off⟩ := mem_filter.mp m
  obtain ⟨hx,sp⟩ := mem_sdiff.mp k
  have xl := (mem_sdiff.mp hx).2
  refine ⟨S.spoke ha hx sp,?_⟩
  intro conflict
  rcases mem_union.mp conflict with left|right
  · obtain ⟨M,h,eq⟩ := mem_image.mp left
    obtain ⟨hm,am⟩ := mem_thru.mp h
    have e := low_inj eq
    change _ = p x at e
    apply off
    rw [← e]
    by_cases ml : M = L
    · simp [ml,taken]
    · simp only [ml,↓reduceIte]
      exact mem_insert_of_mem (mem_image_of_mem _ (hitAnchor hm ml ha am))
  · obtain ⟨M,h,eq⟩ := mem_image.mp right
    obtain ⟨hm,xm⟩ := mem_thru.mp h
    have ne : M ≠ L := fun e => xl (e ▸ xm)
    have e := low_inj eq
    simp only [ne,↓reduceIte] at e
    exact mid_off lab (off_sub M L) (S.project zero hm ne) (mem_sdiff.mpr ⟨xm,xl⟩) e
end EFL13M33Three.QuadNine

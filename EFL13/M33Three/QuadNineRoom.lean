module
public import EFL13.M33Three.QuadNineShelf
public import EFL13.M33Three.QuadNineFree
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13Geometry (Family count)

def baseInk (L : Line) (c : Line → Shade) (u : Shade) (M : Line) :=
  low (if M=L then u else c (M \ L))

theorem Quad.shelfPaint (S : Quad F L) (c : Line → Shade) (u : Shade)
    (works : Works (outside L) (outer F L) c)
    (fits : ∀ a ∈ L, Fits c u (pairsAt F L a)) : Paint F L (baseInk L c u) := by
  let C (M : Line) := low (if M=L then u else c (M \ L))
  have p : Paint F L C := by
    refine ⟨?_,fun M _ => (show (C M).val < 9 from Fin.isLt (if M=L then u else c (M \ L)))⟩
    intro M m N n ne hit eq
    obtain ⟨x,hx,kx⟩ := not_disjoint_iff.mp hit
    unfold C at eq
    have same := low_inj eq
    have unique (ml : M ≠ L) (e : M \ L = N \ L) : False := by
      have bd := S.g.linear M (mem_filter.mp m).1 N (mem_filter.mp n).1 ne
      have sub : M \ L ⊆ M ∩ N := fun _ h =>
        mem_inter.mpr ⟨(mem_sdiff.mp h).1,(mem_sdiff.mp (e ▸ h : _ ∈ N \ L)).1⟩
      have le := card_le_card sub
      have := (mem_filter.mp m).2.resolve_left ml
      omega
    by_cases xl : x ∈ L
    · obtain ⟨inj,free⟩ := fits x xl
      split_ifs at same with ml nl nl
      · exact ne (ml.trans nl.symm)
      · exact free _ (hitAnchor n nl xl kx) same.symm
      · exact free _ (hitAnchor m ml xl hx) same
      · exact unique ml (inj (hitAnchor m ml xl hx) (hitAnchor n nl xl kx) same)
    · have ml : M ≠ L := fun e => xl (e ▸ hx)
      have nl : N ≠ L := fun e => xl (e ▸ kx)
      simp only [ml,nl,↓reduceIte] at same
      exact works _ (S.onNet m ml) _ (S.onNet n nl) (unique ml)
        (not_disjoint_iff.mpr ⟨x,mem_sdiff.mpr ⟨hx,xl⟩,mem_sdiff.mpr ⟨kx,xl⟩⟩) same
  exact p


/-- One omitted position carries the reserved shade u. At each of the
other eight positions the assigned shade is missing from its incident lines. -/
def Vacant (Y : Line) (T : Family) (c : Line → Shade) (p : Lab) (u : Shade) :=
  Set.InjOn p (↑Y : Set Point) ∧
    ∀ x ∈ Y, p x ≠ u → ∀ e ∈ net Y T, x ∈ e → c e ≠ p x

variable {Y : Line} {R : Family} {c : Line → Shade}
def occupied8 (c : Line → Shade) (u : Shade) (R : Finset Line) := insert u (R.image c)
def room8 (Y : Line) (c : Line → Shade) (p : Lab) (u : Shade) (R : Finset Line) : Line :=
  (Y \ support R).filter (fun x => p x ∉ occupied8 c u R)
theorem Row.roomBound (c : Line → Shade) (h : Row Y R) (n : Y.card = 9)
    (lab : Set.InjOn p (↑Y : Set Point)) (u : Shade) :
    lo R.card ≤ (room8 Y c p u R).card := by
  let Z := Y \ support R
  let bad := Z.filter (fun x => p x ∈ occupied8 c u R)
  have cut : bad.card ≤ (occupied8 c u R).card := by
    apply card_le_card_of_injOn p
    · exact fun _ m => (mem_filter.mp m).2
    · exact lab.mono fun _ m => (mem_sdiff.mp (mem_filter.mp m).1).1
  have t : (occupied8 c u R).card ≤ R.card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
  have decomp : bad.card + (room8 Y c p u R).card = Z.card :=
    card_filter_add_card_filter_not (s := Z) (fun x => p x ∈ occupied8 c u R)
  have rem : Y.card - (support R).card ≤ Z.card := le_card_sdiff _ _
  rw [h.card] at rem
  unfold lo
  omega

theorem Quad.slotCell (S : Quad F L) (vac : Vacant (outside L) (outer F L) c p u)
    {a : Point} (ha : a ∈ L)
    {z : Cell} (mem : z ∈ cells p (room8 (outside L) c p u (pairsAt F L a))) :
    (a,z.1) ∈ E F L ∧ low z.2 ∉ cols F L (baseInk L c u) a ∪ cols F L (baseInk L c u) z.1 := by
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
    · simp [ml,occupied8]
    · simp only [ml,↓reduceIte]
      exact mem_insert_of_mem (mem_image_of_mem _ (hitAnchor hm ml ha am))
  · obtain ⟨M,h,eq⟩ := mem_image.mp right
    obtain ⟨hm,xm⟩ := mem_thru.mp h
    have ne : M ≠ L := fun e => xl (e ▸ xm)
    have e := low_inj eq
    simp only [ne,↓reduceIte] at e
    exact vac.2 x hx (fun e => off (mem_insert.mpr (.inl e))) _ (S.onNet hm ne)
      (mem_sdiff.mpr ⟨xm,xl⟩) e
end EFL13M33Three.QuadNine

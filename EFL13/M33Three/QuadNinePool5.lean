module
public import EFL13.M33Three.QuadNineCheck6
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13Geometry (Family)
variable {Y : Line} {T R : Family} {c : Line → Shade} {W : Fin 4 → Board}
structure Flex (Y : Line) (T : Family) (c : Line → Shade) (W : Fin 4 → Board) : Prop where
  free : ∀ i, ∀ z ∈ W i, z.1 ∈ Y ∧ z.2 ≠ 8 ∧ ∀ M ∈ net Y T, z.1 ∈ M → c M ≠ z.2
  points : ∀ i, Set.InjOn Prod.fst (↑(W i) : Set Cell)
  shades : ∀ i, Set.InjOn Prod.snd (↑(W i) : Set Cell)
  unique : ∀ i j, ∀ z ∈ W i, z ∈ W j → i = j
  flex : ∀ i, 5 ≤ (W i).card

def FlexReady (c : Line → Shade) (W : Fin 4 → Board) (R : Family) :=
  SixReady c W R ∧ ∀ M ∈ R, ∀ i, 6 ≤ (W i).card ∨
    (∀ x ∈ W i, ∀ y ∈ W i, x.1 ∈ M → y.1 ∈ M → x = y)

theorem Flex.enough (G : Flex Y T c W) (h : Row Y R) (i : Fin 4)
    (ok : FlexReady c W R) :
    5 ≤ 2*R.card + (keep7 c R (W i)).card := by
  by_cases two : R.card = 2
  · obtain ⟨M,N,d,rfl⟩ := card_eq_two.mp two
    obtain ⟨z,hz,m,n,x,y⟩ := ok.1 M (by simp) N (by simp) d i
    have mem : z ∈ keep7 c {M,N} (W i) := by
      simp [keep7,support,hz,m,n,x,y]
    have := card_pos.mpr ⟨z,mem⟩
    omega
  let A := (W i).filter (fun z => z.1 ∉ support R)
  have bd : ((W i).filter (fun z => z.1 ∈ support R)).card ≤ (support R).card := by
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ m => (mem_filter.mp m).2
    · exact (G.points i).mono fun _ m => (mem_filter.mp m).1
  have cut : (A.filter (fun z => z.2 ∈ R.image c)).card ≤ (R.image c).card := by
    apply card_le_card_of_injOn Prod.snd
    · exact fun _ m => (mem_filter.mp m).2
    · exact (G.shades i).mono fun _ m => (mem_filter.mp (mem_filter.mp m).1).1
  have d1 : ((W i).filter (fun z => z.1 ∈ support R)).card + A.card = (W i).card :=
    card_filter_add_card_filter_not (s := W i) (fun z => z.1 ∈ support R)
  have d2 : (A.filter (fun z => z.2 ∈ R.image c)).card + (keep7 c R (W i)).card = A.card :=
    card_filter_add_card_filter_not (s := A) (fun z => z.2 ∈ R.image c)
  have rem : (R.image c).card ≤ R.card := card_image_le
  have := G.flex i
  have extra : R.card = 1 → 6 ≤ (W i).card ∨
      ((W i).filter (fun z => z.1 ∈ support R)).card ≤ 1 := by
    intro one
    obtain ⟨M,eq⟩ := card_eq_one.mp one
    rcases ok.2 M (by rw [eq];simp) i with b|b
    · exact .inl b
    right
    rw [eq,show support {M} = M by simp [support]]
    exact card_le_one.mpr (fun x mx y my => b x (mem_filter.mp mx).1 y
      (mem_filter.mp my).1 (mem_filter.mp mx).2 (mem_filter.mp my).2)
  rw [h.card] at bd
  omega

theorem Quad.flexCell (S : Quad F L) (G : Flex (outside L) (outer F L) c W)
    (i : Fin 4) {a : Point} (ha : a ∈ L) {z : Cell}
    (mem : z ∈ keep7 c (pairsAt F L a) (W i)) :
    (a,z.1) ∈ E F L ∧ low z.2 ∉ cols F L (baseInk L c 8) a ∪ cols F L (baseInk L c 8) z.1 := by
  obtain ⟨k,off⟩ := mem_filter.mp mem
  obtain ⟨u0,sp⟩ := mem_filter.mp k
  obtain ⟨hx,res,free⟩ := G.free i z u0
  have xl := (mem_sdiff.mp hx).2
  refine ⟨S.spoke ha hx sp,?_⟩
  intro conflict
  rcases mem_union.mp conflict with left|right
  · obtain ⟨M,h,eq⟩ := mem_image.mp left
    obtain ⟨hm,am⟩ := mem_thru.mp h
    have e := low_inj eq
    by_cases ml : M = L
    · simp only [ml,↓reduceIte] at e
      exact res e.symm
    · simp only [ml,↓reduceIte] at e
      exact off (mem_image.mpr ⟨_,hitAnchor hm ml ha am,e⟩)
  · obtain ⟨M,h,eq⟩ := mem_image.mp right
    obtain ⟨hm,xm⟩ := mem_thru.mp h
    have ne : M ≠ L := fun e => xl (e ▸ xm)
    have e := low_inj eq
    simp only [ne,↓reduceIte] at e
    exact free _ (S.onNet hm ne) (mem_sdiff.mpr ⟨xm,xl⟩) e

theorem Quad.withFlex (S : Quad F L)
    (works : Works (outside L) (outer F L) c)
    (fits : ∀ a ∈ L, Fits c 8 (pairsAt F L a))
    (G : Flex (outside L) (outer F L) c W)
    (ok : ∀ a ∈ L, FlexReady c W (pairsAt F L a)) : Colorable F := by
  obtain ⟨P⟩ := S.order
  let A (a : Point) := keep7 c (pairsAt F L a) (W (P.index a))
  have sub (a : Point) : A a ⊆ W (P.index a) := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have patch : Patch F L (baseInk L c 8) A := by
    refine ⟨fun a ha _ mem => S.flexCell G (P.index a) ha mem,?_,?_,?_,?_⟩
    · exact fun a _ => (G.points _).mono (show (↑(A a) : Set Cell) ⊆ ↑(W (P.index a)) from sub a)
    · exact fun a _ => (G.shades _).mono (show (↑(A a) : Set Cell) ⊆ ↑(W (P.index a)) from sub a)
    · exact fun a ha b hb z za zb => P.unique ha hb (G.unique _ _ z (sub a za) (sub b zb))
    · intro a ha
      have h := G.enough (S.matching ha) (P.index a) (ok a ha)
      rw [S.pairCount] at h
      exact h
  exact patch.complete S.g S.hl S.four (S.shelfPaint c 8 works fits)
end EFL13M33Three.QuadNine

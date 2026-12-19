module
public import EFL13.M33Three.FourRepairPick
@[expose] public section
namespace EFL13M33Three.Tri345
open FourRepair
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular
variable {Q : Family} {T : Line} {a b c x y : Fin 13}

theorem general_degree_bound (lin : Linear Q) (eq : T = {a,b,c})
    (xt : x ∉ T) (xa : x ∈ adj Q a) :
    degree Q x + (if x ∈ adj Q b then 1 else 0) + (if x ∈ adj Q c then 1 else 0) ≤ (through (away Q T) x).card + 2 := by
  let G := through (tri Q) x
  have bound (z : Fin 13) (e : z ≠ x) :
      (through G z).card + (if x ∈ adj Q z then 1 else 0) ≤ 1 := by
    by_cases h : x ∈ adj Q z
    · have empty : through G z = ∅ := by
        apply eq_empty_of_forall_notMem
        intro L hl
        obtain ⟨l,zl⟩ := mem_filter.mp hl
        exact excluded lin h (mem_filter.mp l).1 zl (mem_filter.mp l).2
      simp [empty,h]
    rw [ite_eq_right h,Nat.add_zero]
    apply card_le_one.mpr
    intro L l M m
    obtain ⟨ll,zl⟩ := mem_filter.mp l
    obtain ⟨mm,zm⟩ := mem_filter.mp m
    by_contra ne
    have d := punctured_disjoint lin x (mem_filter.mp (mem_filter.mp ll).1).1
      (mem_filter.mp (mem_filter.mp mm).1).1 (mem_filter.mp ll).2 (mem_filter.mp mm).2 ne
    exact disjoint_left.mp d (mem_erase.mpr ⟨e,zl⟩) (mem_erase.mpr ⟨e,zm⟩)
  have incl : G ⊆ through (away Q T) x ∪ through G b ∪ through G c := by
    intro L l
    obtain ⟨lt,xl⟩ := mem_filter.mp l
    by_cases bl : b ∈ L
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨l,bl⟩))
    by_cases cl : c ∈ L
    · exact mem_union_right _ (mem_filter.mpr ⟨l,cl⟩)
    have al := excluded lin (reverse_adj xa) lt xl
    have dis : Disjoint T L := by
      rw [eq]
      simp [al,bl,cl]
    exact mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨mem_filter.mpr ⟨lt,by rw [disjoint_iff_inter_eq_empty.mp dis,card_empty]⟩,xl⟩))
  have bb := bound b (by intro e; exact xt (by rw [eq,← e];simp))
  have cc := bound c (by intro e; exact xt (by rw [eq,← e];simp))
  have := card_le_card incl
  have := card_union_le (through (away Q T) x) (through G b)
  have := card_union_le (through (away Q T) x ∪ through G b) (through G c)
  change G.card + _ + _ ≤ (through (away Q T) x).card + 2
  omega


def palette : Line := {0,1,2,3,4,5,6,7,8}
def avail (Q : Family) (T : Line) (c : Fin 13) (g : Line → Fin 13) (k x : Fin 13) :=
  palette \ (insert k ((through (core Q T) c).image g) ∪ (through (tri Q) x).image g)

theorem rowCount (ht : T ∈ tri Q) {i : Fin 13} (it : i ∈ T) :
    (through (core Q T) i).card + 1 = degree Q i := by
  have eq : through (core Q T) i = (through (tri Q) i).erase T := by
    ext L
    constructor
    · intro l
      obtain ⟨t,p,n⟩ := row_mem it l
      exact mem_erase.mpr ⟨n,mem_filter.mpr ⟨t,p⟩⟩
    intro l
    obtain ⟨n,p⟩ := mem_erase.mp l
    obtain ⟨t,il⟩ := mem_filter.mp p
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨n,(mem_filter.mp t).1⟩,
      Or.inl (mem_filter.mp t).2⟩,il⟩

  have h : T ∈ through (tri Q) i := mem_filter.mpr ⟨ht,it⟩
  rw [eq,card_erase_of_mem h]
  exact Nat.sub_add_cancel (card_pos.mpr ⟨_,h⟩)

theorem supply (lin : Linear Q) (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (dc : degree Q c = 3) (g : Line → Fin 13) (k : Fin 13) (xc : x ∈ adj Q c) :
    4 + (if x ∈ adj Q b then 1 else 0) ≤
       (avail Q T c g k x).card + (through (away Q T) x).card := by
  have ct : c ∈ T := by simp [eq]
  have e : T = {c,a,b} := by rw [eq];ext; simp only [mem_insert,mem_singleton];tauto
  have d := general_degree_bound lin e (excluded lin xc ht ct) xc
  have r := rowCount ht ct
  let I := insert k ((through (core Q T) c).image g)
  let J := (through (tri Q) x).image g
  have hI : I.card ≤ (through (core Q T) c).card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
  have hJ : J.card ≤ degree Q x := card_image_le
  have u := card_union_le I J
  have h : palette.card ≤ (avail Q T c g k x).card + (I ∪ J).card := by
    change palette.card ≤ (palette \ (I ∪ J)).card + (I ∪ J).card
    exact card_le_card_sdiff_add_card
  rw [show palette.card = 9 by decide] at h
  omega

end EFL13M33Three.Tri345

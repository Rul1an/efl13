module
public import EFL13.M33Three.FourRepairRows
@[expose] public section
namespace EFL13M33Three.FourRepair
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular
variable {Q : Family} {T : Line} {a b c x y : Fin 13}

theorem degree_bound (lin : Linear Q) (eq : T = {a,b,c})
    (xt : x ∉ T) (xa : x ∈ adj Q a) (few : (through (away Q T) x).card ≤ 1) :
    degree Q x + (if x ∈ adj Q b then 1 else 0) + (if x ∈ adj Q c then 1 else 0) ≤ 3 := by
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
  change G.card + _ + _ ≤ 3
  omega

def options (Q : Family) (T : Line) (a x : Fin 13) (g : Line → Fin 13) :=
  (adj Q x \ T).filter (fun y => g {x,y} ∉ (through (core Q T) a).image g)

theorem options_bound (lin : Linear Q) (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (xa : x ∈ adj Q a) (few : (through (away Q T) x).card ≤ 1)
    (small : (through (core Q T) a).card ≤ 3)
    {g : Line → Fin 13} (ok : Proper (core Q T) g) :
    2 + (if x ∈ adj Q b then 1 else 0) + (if x ∈ adj Q c then 1 else 0) ≤
      (options Q T a x g).card := by
  have xt := excluded lin xa ht (by simp [eq])
  have deg := degree_bound lin eq xt xa few
  have size := adj_size lin cov cap x
  let I := adj Q x ∩ T
  have inc : I ⊆ insert a (({b} : Line).filter (x ∈ adj Q ·) ∪ ({c} : Line).filter (x ∈ adj Q ·)) := by
    intro i hi
    obtain ⟨ix,it⟩ := mem_inter.mp hi
    have h := reverse_adj ix
    simp only [eq,mem_insert,mem_singleton] at it
    simp only [mem_insert,mem_union,mem_filter,mem_singleton]
    grind
  have bound := card_le_card inc
  have ib : I.card ≤ 1 + (if x ∈ adj Q b then 1 else 0) + (if x ∈ adj Q c then 1 else 0) := by
    have := card_insert_le a (({b} : Line).filter (x ∈ adj Q ·) ∪ ({c} : Line).filter (x ∈ adj Q ·))
    have := card_union_le (({b} : Line).filter (x ∈ adj Q ·)) (({c} : Line).filter (x ∈ adj Q ·))
    simp only [filter_singleton] at *
    split_ifs at * <;> simp only [card_empty,card_singleton] at * <;> omega
  let W := (adj Q x \ T) \ options Q T a x g
  let f := fun y => g {x,y}
  have phys (y) (hy : y ∈ W) : ({x,y} : Line) ∈ core Q T := by
    obtain ⟨hy,yt⟩ := mem_sdiff.mp (mem_sdiff.mp hy).1
    have ne : ({x,y} : Line) ≠ T := by intro e; exact xt (by rw [← e];simp)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,(adj_iff.mp hy).2⟩,Or.inr (by simp [xt,yt])⟩
  have inj : Set.InjOn f W := by
    intro y hy z hz e
    by_cases same : ({x,y} : Line) = {x,z}
    · have yz : y ∈ ({x,z} : Line) := by rw [← same];simp
      simpa [(adj_iff.mp (mem_sdiff.mp (mem_sdiff.mp hy).1).1).1.symm] using yz
    exact (ok _ (phys y hy) _ (phys z hz) same ⟨x,by simp⟩ e).elim
  have sub : W.image f ⊆ (through (core Q T) a).image g := by
    intro k hk
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
    obtain ⟨m,n⟩ := mem_sdiff.mp hy
    by_contra no
    exact n (mem_filter.mpr ⟨m,no⟩)
  have lim := (card_le_card sub).trans card_image_le
  rw [card_image_of_injOn inj] at lim
  have p := card_sdiff_add_card_inter (adj Q x) T
  change _ + I.card = _ at p
  have q : (adj Q x \ T).card ≤ W.card + (options Q T a x g).card := card_le_card_sdiff_add_card
  omega
end EFL13M33Three.FourRepair

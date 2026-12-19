module
public import EFL13.M33Three.ReciprocalTwoBatchJoinOne
public import EFL13.M33Three.ReciprocalTwoBatchDrop
public import EFL13.M33Three.ReciprocalTwoBatchRetainedTwo
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset Outside
open QuadNine (net Row Works Shade)
set_option maxHeartbeats 4800000
variable {Q A B C R S : Family} {T M N : Line} {a b c x y : Fin 13}
theorem dropFree (q : LL.Space Q) (t : T ∈ tri Q) (eq : T = {a,b,c})
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (sub : R ⊆ fan60 Q T a)
    (da : 7 ≤ degree Q a + R.card) (db : 5 ≤ degree Q b) (dc : 5 ≤ degree Q c)
    (n : N ∈ fan60 Q T b)
    (g : Line → Shade) (good : Works Tᶜ (away Q T) g)
    (available : ∃ k : Fin 13, k.val < 9 ∧ ∀ L ∈ R ∪ (fan60 Q T b).erase N ∪ fan60 Q T c,
      (g (L \ T)).val ≠ k.val)
    (ra : Set.InjOn (fun L : Line => g (L \ T)) (↑R : Set Line))
    (rb : Rain60 g (((fan60 Q T b).erase N).image fun L => L \ T)) (rc : Rain60 g (row60 Q T c)) : Colorable Q := by

  have at' : a ∈ T := by simp [eq]
  have bt : b ∈ T := by simp [eq]
  have ct : c ∈ T := by simp [eq]
  have sa := reserveBound q t cap at' sub da
  have incl := erase_subset N (fan60 Q T b)
  obtain ⟨f,pf,lo⟩ := retainedTwoFree q t eq cap sub incl g good available ra (projectedRain q t bt incl g rb) rc
  have sb := leftCount q t cap bt incl (k:=3) (by
    have := fanCount t bt
    rw [card_erase_of_mem n]
    omega)
  have sc := leftCount q t cap ct (Subset.refl _) (k:=2) (by
    have := fanCount t ct
    omega)
  obtain ⟨h,ph,hi⟩ := joinThreeOne q.linear ab ac bc
    (fun _ m => (reserveInfo q t at' bt ab m).1)
    (fun _ m => (reserveInfo q t bt at' ab.symm m).1)
    (fun _ m => (reserveInfo q t ct at' ac.symm m).1)
    (fun L l => ⟨(reserveInfo q t at' bt ab l).2.1,(reserveInfo q t at' bt ab l).2.2,
      (reserveInfo q t at' ct ac l).2.2,cap L (reserveInfo q t at' bt ab l).1⟩)
    (fun _ l => ⟨(reserveInfo q t bt at' ab.symm l).2.1,(reserveInfo q t bt at' ab.symm l).2.2,
      (reserveInfo q t bt ct bc l).2.2,cap _ (reserveInfo q t bt ct bc l).1⟩)
    (fun _ l => ⟨(reserveInfo q t ct at' ac.symm l).2.1,(reserveInfo q t ct at' ac.symm l).2.2,
      (reserveInfo q t ct bt bc.symm l).2.2,reservePair q cap l⟩) sa sb sc
    (fun _ l _ m u v => (singleDrop q cap l u).trans (singleDrop q cap m v).symm)
  exact layLowHigh pf lo ph hi (by
    intro L l
    apply mem_union.mpr
    exact or_iff_not_imp_left.mpr (fun z => by
      by_contra v
      exact z (mem_sdiff.mpr ⟨l,v⟩)))


theorem dropSolve (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (h : Centre60 Q T a b c)
    (da : 5 ≤ degree Q a) (dc : 5 ≤ degree Q c) (taken : N ∈ fan60 Q T b)
    (g : Line → Shade) (good : Works Tᶜ (away Q T) g)
    (rb : Rain60 g (((fan60 Q T b).erase N).image fun L => L \ T)) (rc : Rain60 g (row60 Q T c))
    (ok : Separates g (row60 Q T a) (((fan60 Q T b).erase N).image fun L => L \ T) (row60 Q T c)) : Colorable Q := by
  obtain ⟨L,l,M,m,d,u,un,ul,um⟩ := ok
  obtain ⟨X,x,rfl⟩ := mem_image.mp l
  obtain ⟨Y,y,rfl⟩ := mem_image.mp m
  have ne : X ≠ Y := fun e => d (by rw [e])
  have sub : ({X,Y} : Family) ⊆ fan60 Q T a := by
    intro N n
    simp only [mem_insert,mem_singleton] at n
    rcases n with rfl|rfl
    · exact x
    exact y
  have two : ({X,Y} : Family).card = 2 := by simp [ne]
  apply dropFree q h.mem h.shape h.ab h.ac h.bc cap sub
    (by omega) (dc.trans h.sorted.1) dc taken g good _ _ rb rc
  · refine ⟨⟨u.val,by have := u.isLt; omega⟩,u.isLt,?_⟩
    intro N n eq
    have e : g (N \ T) = u := Fin.ext eq
    rcases mem_union.mp n with l|l
    · rcases mem_union.mp l with z|z
      · simp only [mem_insert,mem_singleton] at z
        rcases z with rfl|rfl
        · exact ul e
        exact um e
      exact un (mem_image.mpr ⟨N \ T,mem_union_left _ (mem_image_of_mem _ z),e⟩)
    exact un (mem_image.mpr ⟨N \ T,mem_union_right _ (mem_image_of_mem _ l),e⟩)
  intro U r V s eq
  change U ∈ ({X,Y} : Family) at r
  change V ∈ ({X,Y} : Family) at s
  simp only [mem_insert,mem_singleton] at r s
  rcases r with rfl|rfl <;> rcases s with rfl|rfl <;> first | rfl | exact (d eq).elim | exact (d eq.symm).elim

end EFL13M33Three.NineSplit

module
public import EFL13.M33Three.ReciprocalTwoBatchTwoHigh
public import EFL13.M33Three.ReciprocalTwoBatchDrop
public import EFL13.M33Three.ReciprocalTwoBatchRetainedTwo
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset Outside
open QuadNine (net Row Works Shade)
set_option maxHeartbeats 4800000
variable {Q A B C R S : Family} {T M N : Line} {a b c x y : Fin 13}
theorem dualFree (q : LL.Space Q) (t : T ∈ tri Q) (eq : T = {a,b,c})
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (sub : R ⊆ fan60 Q T a)
    (da : 7 ≤ degree Q a + R.card) (db : 7 ≤ degree Q b + S.card) (dc : 5 ≤ degree Q c)
    (incl : S ⊆ fan60 Q T b)
    (g : Line → Shade) (good : Works Tᶜ (away Q T) g)
    (available : ∃ k : Fin 13, k.val < 9 ∧ ∀ L ∈ R ∪ S ∪ fan60 Q T c,
      (g (L \ T)).val ≠ k.val)
    (ra : Set.InjOn (fun L : Line => g (L \ T)) (↑R : Set Line))
    (rb : Set.InjOn (fun L : Line => g (L \ T)) (↑S : Set Line)) (rc : Rain60 g (row60 Q T c)) : Colorable Q := by

  have at' : a ∈ T := by simp [eq]
  have bt : b ∈ T := by simp [eq]
  have ct : c ∈ T := by simp [eq]
  have sa := reserveBound q t cap at' sub da
  obtain ⟨f,pf,lo⟩ := retainedTwoFree q t eq cap sub incl g good available ra rb rc
  have sb := reserveBound q t cap bt incl db
  have sc := leftCount q t cap ct (Subset.refl _) (k:=2) (by
    have := fanCount t ct
    omega)
  obtain ⟨h,ph,hi⟩ := joinTwoHigh q.linear ab ac bc
    (fun _ m => (reserveInfo q t at' bt ab m).1)
    (fun _ m => (reserveInfo q t bt at' ab.symm m).1)
    (fun _ m => (reserveInfo q t ct at' ac.symm m).1)
    (fun L l => ⟨(reserveInfo q t at' bt ab l).2.1,(reserveInfo q t at' bt ab l).2.2,
      (reserveInfo q t at' ct ac l).2.2,cap L (reserveInfo q t at' bt ab l).1⟩)
    (fun _ l => ⟨(reserveInfo q t bt at' ab.symm l).2.1,(reserveInfo q t bt at' ab.symm l).2.2,
      (reserveInfo q t bt ct bc l).2.2,cap _ (reserveInfo q t bt ct bc l).1⟩)
    (fun _ l => ⟨(reserveInfo q t ct at' ac.symm l).2.1,(reserveInfo q t ct at' ac.symm l).2.2,
      (reserveInfo q t ct bt bc.symm l).2.2,reservePair q cap l⟩) sa sb sc
  exact layLowHigh pf lo ph hi (by
    intro L l
    apply mem_union.mpr
    exact or_iff_not_imp_left.mpr (fun z => by
      by_contra v
      exact z (mem_sdiff.mpr ⟨l,v⟩)))



theorem dualSize (q : LL.Space Q) (t : T ∈ tri Q) (eq : T = {a,b,c})
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (sub : R ⊆ fan60 Q T a) (incl : S ⊆ fan60 Q T b)
    (da : 7 ≤ degree Q a + R.card) (db : 7 ≤ degree Q b + S.card) (dc : 5 ≤ degree Q c)
    (lim : R.card + S.card + degree Q c ≤ 9)
    (g : Line → Shade) (good : Works Tᶜ (away Q T) g)
    (ra : Set.InjOn (fun L : Line => g (L \ T)) (↑R : Set Line))
    (rb : Set.InjOn (fun L : Line => g (L \ T)) (↑S : Set Line))
    (rc : Rain60 g (row60 Q T c)) : Colorable Q := by
  let U := R ∪ S ∪ fan60 Q T c
  let f (L : Line) := g (L \ T)
  have bd : (U.image f).card ≤ 8 := by
    refine card_image_le.trans ?_
    have := fanCount t (show c ∈ T by simp [eq])
    exact (card_union_le _ _).trans (by have := card_union_le R S; omega)
  obtain ⟨i,_,fresh⟩ := exists_mem_notMem_of_card_lt_card
    (show (U.image f).card < (univ : Finset Shade).card by rw [card_univ,Fintype.card_fin]; omega)
  apply dualFree q t eq ab ac bc cap sub da db dc incl g good _ ra rb rc
  refine ⟨⟨i.val,by have := i.isLt; omega⟩,i.isLt,?_⟩
  intro L l e
  exact fresh (mem_image.mpr ⟨L,l,Fin.ext e⟩)

end EFL13M33Three.NineSplit

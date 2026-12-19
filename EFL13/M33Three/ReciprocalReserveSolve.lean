module
public import EFL13.M33Three.ReciprocalReserveCore
public import EFL13.M33Three.ReciprocalReserveJoin
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset Outside
open QuadNine (net Row Works Shade)
set_option maxHeartbeats 4800000
variable {Q A B C R G : Family} {T M N : Line} {a b c x y : Fin 13}

theorem reserveSolve (q : LL.Space Q) (t : T ∈ tri Q) (eq : T = {a,b,c})
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (sub : R ⊆ fan60 Q T a)
    (bound : R.card + degree Q b + degree Q c ≤ 10)
    (da : 7 ≤ degree Q a + R.card) (db : 4 ≤ degree Q b) (dc : 4 ≤ degree Q c)
    (g : Line → Shade) (good : Works Tᶜ (away Q T) g)
    (ra : Set.InjOn (fun L : Line => g (L \ T)) (↑R : Set Line))
    (rb : Rain60 g (row60 Q T b)) (rc : Rain60 g (row60 Q T c)) : Colorable Q := by
  obtain ⟨f,pf,lo⟩ := retainedCore q t eq cap sub bound g good ra rb rc
  have at' : a ∈ T := by simp [eq]
  have bt : b ∈ T := by simp [eq]
  have ct : c ∈ T := by simp [eq]
  have sa := reserveBound q t cap at' sub da
  have sb := fullReserveBound q t cap bt db
  have sc := fullReserveBound q t cap ct dc
  obtain ⟨h,ph,hi⟩ := joinThree q.linear ab ac bc
    (fun _ m => (reserveInfo q t at' bt ab m).1)
    (fun _ m => (reserveInfo q t bt at' ab.symm m).1)
    (fun _ m => (reserveInfo q t ct at' ac.symm m).1)
    (fun L l => ⟨(reserveInfo q t at' bt ab l).2.1,(reserveInfo q t at' bt ab l).2.2,
      (reserveInfo q t at' ct ac l).2.2,cap L (reserveInfo q t at' bt ab l).1⟩)
    (fun _ l => ⟨(reserveInfo q t bt at' ab.symm l).2.1,(reserveInfo q t bt at' ab.symm l).2.2,
      (reserveInfo q t bt ct bc l).2.2,reservePair q cap l⟩)
    (fun _ l => ⟨(reserveInfo q t ct at' ac.symm l).2.1,(reserveInfo q t ct at' ac.symm l).2.2,
      (reserveInfo q t ct bt bc.symm l).2.2,reservePair q cap l⟩) sa sb sc
  exact layLowHigh pf lo ph hi (by
    intro L l
    apply mem_union.mpr
    exact or_iff_not_imp_left.mpr (fun z => by
      by_contra v
      exact z (mem_sdiff.mpr ⟨l,v⟩)))

theorem twoRows (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (h : Centre60 Q T a b c) (da : degree Q a = 6) (dc : 4 ≤ degree Q c)
    (bound : degree Q b + degree Q c ≤ 9)
    (g : Line → Shade) (good : Works Tᶜ (away Q T) g)
    (rb : Rain60 g (row60 Q T b)) (rc : Rain60 g (row60 Q T c)) : Colorable Q := by
  have size := fanCount h.mem (show a ∈ T by simp [h.shape])
  obtain ⟨L,l⟩ := card_pos.mp (show 0 < (fan60 Q T a).card by omega)
  apply reserveSolve (R:={L}) q h.mem h.shape h.ab h.ac h.bc cap (singleton_subset_iff.mpr l)
    (by rw [card_singleton]; omega) (by rw [card_singleton]; omega) (dc.trans h.sorted.1) dc g good _ rb rc
  intro M m N n _
  exact (mem_singleton.mp m).trans (mem_singleton.mp n).symm
end EFL13M33Three.NineSplit

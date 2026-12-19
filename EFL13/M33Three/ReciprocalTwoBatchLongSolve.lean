module
import all EFL13.M33Three.ReciprocalTwoBatchZeroSolve
public import EFL13.M33Three.ReciprocalTwoBatchLongEmpty
public import EFL13.M33Three.ReciprocalTwoBatchHigh312
public import Batteries.Tactic.OpenPrivate
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000

open private layTenThree from EFL13.M33Three.ReciprocalTwoBatchZeroSolve

theorem longSolve {Q : Family} {T : Line} {a b c : Fin 13}
    (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (da : degree Q a = 6) (db : degree Q b = 6) (dc : 5 ≤ degree Q c)
    (one : (Outside.away Q T).card ≤ 1) (g : Line → Shade) (good : Works Tᶜ ∅ g)
    (ra : varied44 g (row60 Q T a))
    (rb : ∃ L ∈ row60 Q T b, Rain60 g ((row60 Q T b).erase L))
    (rc : Rain60 g (row60 Q T c)) : Colorable Q := by
  have at' : a ∈ T := by simp [h.shape]
  have bt : b ∈ T := by simp [h.shape]
  have ct : c ∈ T := by simp [h.shape]
  obtain ⟨R,r,r2,ir⟩ := retainPair44 ra
  obtain ⟨L,l,rain⟩ := rb
  obtain ⟨M,m,rfl⟩ := mem_image.mp l
  let S := (fan60 Q T b).erase M
  have sub : S ⊆ fan60 Q T b := erase_subset _ _
  have s4 : S.card = 4 := by
    have := fanCount h.mem bt
    rw [show S = (fan60 Q T b).erase M from rfl,card_erase_of_mem m]
    omega
  have inj := projInj q h.mem bt (Subset.refl (fan60 Q T b))
  have part : S.image (fun U => U \ T) ⊆ (row60 Q T b).erase (M \ T) := by
    intro N n
    obtain ⟨U,u,rfl⟩ := mem_image.mp n
    exact mem_erase.mpr ⟨fun e => (mem_erase.mp u).1 (inj (sub u) m e),
      mem_image_of_mem _ (sub u)⟩
  have is' := projectedRain q h.mem bt sub g (fun _ x _ y => rain (part x) (part y))
  obtain ⟨f,pf,lo⟩ := retainedAtMostOne q h.mem h.shape cap r sub g good one ir is' rc
  have sa := leftCount q h.mem cap at' r (k:=3) (by omega)
  have sb := leftCount q h.mem cap bt sub (k:=1) (by omega)
  have sc := leftCount q h.mem cap ct (Subset.refl _) (k:=2) (by
    have := fanCount h.mem ct
    omega)
  obtain ⟨z,pz,hi⟩ := joinHigh312 q.linear h.ab h.ac h.bc
    (fun _ m => (reserveInfo q h.mem at' bt h.ab m).1)
    (fun _ m => (reserveInfo q h.mem bt at' h.ab.symm m).1)
    (fun _ m => (reserveInfo q h.mem ct at' h.ac.symm m).1)
    (fun L l => ⟨(reserveInfo q h.mem at' bt h.ab l).2.1,(reserveInfo q h.mem at' bt h.ab l).2.2,
      (reserveInfo q h.mem at' ct h.ac l).2.2,cap L (reserveInfo q h.mem at' bt h.ab l).1⟩)
    (fun L l => ⟨(reserveInfo q h.mem bt at' h.ab.symm l).2.1,(reserveInfo q h.mem bt at' h.ab.symm l).2.2,
      (reserveInfo q h.mem bt ct h.bc l).2.2,cap L (reserveInfo q h.mem bt at' h.ab.symm l).1⟩)
    (fun _ l => ⟨(reserveInfo q h.mem ct at' h.ac.symm l).2.1,
      (reserveInfo q h.mem ct at' h.ac.symm l).2.2,
      (reserveInfo q h.mem ct bt h.bc.symm l).2.2,
      reservePair q cap l⟩) sa sb sc
  apply layTenThree pf lo pz hi
  intro L l
  exact mem_union.mpr (or_iff_not_imp_right.mpr (fun n => mem_sdiff.mpr ⟨l,n⟩))

theorem closeLong {Q : Family} {T : Line} {a b c : Fin 13}
    (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (da : degree Q a = 6) (db : degree Q b = 6) (dc : 5 ≤ degree Q c)
    (one : (Outside.away Q T).card ≤ 1) : Colorable Q := by
  have y : Tᶜ.card = 10 := by rw [card_compl,Fintype.card_fin,(mem_filter.mp h.mem).2]
  obtain ⟨ra,sa⟩ := rowLaw60 q h.mem (show a ∈ T by simp [h.shape])
  obtain ⟨rb,sb⟩ := rowLaw60 q h.mem (show b ∈ T by simp [h.shape])
  obtain ⟨rc,sc⟩ := rowLaw60 q h.mem (show c ∈ T by simp [h.shape])
  obtain ⟨g,w,f,e,i⟩ := longEmpty y ra rb rc (by omega) (by omega) (by omega)
  exact longSolve q cap h da db dc one g w f e i
end EFL13M33Three.QuadNine.Walk10

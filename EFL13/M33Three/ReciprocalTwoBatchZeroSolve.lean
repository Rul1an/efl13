module
public import EFL13.M33Three.ReciprocalTwoBatchOuterShade
public import EFL13.M33Three.ReciprocalTwoBatchThreeLast
public import EFL13.M33Three.ReciprocalTwoBatchTwinSolve
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000

private theorem layTenThree {Q A B : Family} {f g : Line → Fin 13}
    (pf : Proper A f) (lo : ∀ L ∈ A, (f L).val < 10)
    (pg : Proper B g) (hi : ∀ L ∈ B, 10 ≤ (g L).val)
    (incl : Q ⊆ A ∪ B) : Colorable Q := by
  have h := layOK pf pg (by
    rintro M m ⟨L,l,_,e⟩
    have := lo L l
    have := hi M m
    omega)
  refine ⟨fun L => lay A f g L.val,?_⟩
  intro M N ne hit
  obtain ⟨i,u,v⟩ := hit
  exact h _ (incl M.property) _ (incl N.property) (fun eq => ne (Subtype.ext eq))
    ⟨i,mem_inter.mpr ⟨u,v⟩⟩

theorem zeroSolve {Q : Family} {T : Line} {a b c : Fin 13}
    (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (da : degree Q a = 6) (db : degree Q b = 6) (dc : degree Q c = 6)
    (one : (Outside.away Q T).card = 1) (g : Line → Shade) (good : Works Tᶜ ∅ g)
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
  obtain ⟨f,pf,lo⟩ := retainedEmptyFree q h.mem h.shape cap r sub g good one ir is' rc
  have sa := leftCount q h.mem cap at' r (k:=3) (by omega)
  have sb := leftCount q h.mem cap bt sub (k:=1) (by omega)
  have sc := leftCount q h.mem cap ct (Subset.refl _) (k:=0) (by
    have := fanCount h.mem ct
    omega)
  have empty : freshRow Q T c (fan60 Q T c) = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero sc)
  obtain ⟨u,pu,hi⟩ := joinThreeLast q.linear h.ab
    (fun _ m => (reserveInfo q h.mem at' bt h.ab m).1)
    (fun _ m => (reserveInfo q h.mem bt at' h.ab.symm m).1)
    (fun L l => ⟨(reserveInfo q h.mem at' bt h.ab l).2.1,
      (reserveInfo q h.mem at' bt h.ab l).2.2,cap L (reserveInfo q h.mem at' bt h.ab l).1⟩)
    (fun L l => ⟨(reserveInfo q h.mem bt at' h.ab.symm l).2.1,
      (reserveInfo q h.mem bt at' h.ab.symm l).2.2,
      cap L (reserveInfo q h.mem bt at' h.ab.symm l).1⟩) sa sb
  apply layTenThree pf lo pu hi
  intro L l
  apply mem_union.mpr
  apply or_iff_not_imp_right.mpr
  intro v
  apply mem_sdiff.mpr
  rw [empty,union_empty]
  exact ⟨l,v⟩

end EFL13M33Three.QuadNine.Walk10

module
public import EFL13.M33Three.ReserveShared
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}
variable {w h : Fin 13}

theorem close (lin : Linear Q) (b : Balanced Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (clean : Clean Q T) (a : Base Q T A)
    (sub : A ⊆ S) (ok : Six S)
    (serve : ∀ p ∈ Demand Q T, (atPt (pairs Q ∩ S) p).Nonempty) : Colorable Q := by
  apply finish sz cap ok (a.sub.trans sub)
  · intro p
    have d := b.lower p
    have bd := save (A:=S) lin b p
    by_cases ep : degree Q p = 2
    · have h := (a.spare _ (mem_filter.mpr ⟨mem_univ _,ep⟩)).trans
        (card_le_card (filter_subset_filter _ (inter_subset_inter (Subset.refl (pairs Q)) sub)))
      change 2 ≤ (atPt (pairs Q ∩ S) p).card at h
      omega
    omega
  intro p pt
  have l := clean p pt
  have bd := save (A:=S) lin b p
  by_cases ep : degree Q p = 3
  · have ho := card_pos.mpr (serve p (mem_filter.mpr ⟨pt,ep⟩))
    omega
  omega

theorem collision (lin : Linear Q) (b : Balanced Q) (cov : Covers Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (ht : T ∈ tri Q) (clean : Clean Q T) (a : Base Q T A)
    (hh : h ∈ high Q) (ht' : h ∈ T)
    (px : x ∈ Demand Q T) (py : y ∈ Demand Q T) (xy : x ≠ y)
    (eq : Demand Q T = {x,y}) (fx : (helpers Q x).card ≤ 1) (wx : w ∈ helpers Q x)
    (fy : (helpers Q y).card ≤ 1) (wy : w ∈ helpers Q y) : Colorable Q := by
  obtain ⟨xt,dx⟩ := mem_filter.mp px
  obtain ⟨yt,dy⟩ := mem_filter.mp py
  obtain ⟨dw,_,xw⟩ := give lin cov cap ht xt wx
  have yw := (give lin cov cap ht yt wy).2.2
  have ok : Six (insert {y,w} (insert {x,w} A)) := by
    apply shared a.ok (a.less ht x xt dx) (a.less ht y yt dy) ((a.bound _ dw.ge).trans dw.le)
    intro X ax Y ay
    obtain ⟨u,xu⟩ := mem_filter.mp (a.free x dx.ge ax)
    obtain ⟨v,yv⟩ := mem_filter.mp (a.free y dy.ge ay)
    exact ⟨fun e => neighbour lin ht xt yt xy u xu (e.symm ▸ yv),
      meet_all lin b ht hh ht' xt dx yt dy xy fx wx fy wy u xu v yv⟩
  apply close lin b sz cap clean a (fun _ h => mem_insert_of_mem (mem_insert_of_mem h)) ok
  intro p hp
  rw [eq,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl
  · exact ⟨_,mem_filter.mpr ⟨mem_inter.mpr ⟨xw,by simp⟩,by simp⟩⟩
  · exact ⟨_,mem_filter.mpr ⟨mem_inter.mpr ⟨yw,by simp⟩,by simp⟩⟩

theorem selection (lin : Linear Q) (b : Balanced Q) (cov : Covers Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (ht : T ∈ tri Q) (clean : Clean Q T) (link : Linked Q)
    (hh : h ∈ high Q) (ht' : h ∈ T) (ok : Six ((tri Q).erase T)) : Colorable Q := by
  classical
  by_cases route : ∃ f, Route Q T f
  · obtain ⟨_,r⟩ := route
    exact restore lin sz cap b ht clean link ok r
  have ex (p) (hp : p ∈ Demand Q T) := (enough lin b ht (mem_filter.mp hp).1
    (mem_filter.mp hp).2 hh ht').1
  choose! f hf using ex
  have fail : ¬Set.InjOn f ↑(Demand Q T) := fun inj =>
    route ⟨f,fun p hp => give lin cov cap ht (mem_filter.mp hp).1 (hf p hp),inj⟩
  unfold Set.InjOn at fail
  push Not at fail
  obtain ⟨x,px,y,py,same,xy⟩ := fail
  have small : Demand Q T ⊆ T.erase h := by
    intro p hp
    obtain ⟨pt,dp⟩ := mem_filter.mp hp
    refine mem_erase.mpr ⟨?_,pt⟩
    rintro rfl
    have := (mem_filter.mp hh).2
    omega
  have szD : (Demand Q T).card ≤ 2 :=
    (card_le_card small).trans (by rw [card_erase_of_mem ht',(mem_filter.mp ht).2])
  have eq := (eq_of_subset_of_card_le (insert_subset px (singleton_subset_iff.mpr py))
    (by rw [card_pair xy]; exact szD)).symm
  have force (u v) (a : u ∈ helpers Q x) (c : v ∈ helpers Q y) : u = v := by
    by_contra ne
    apply route
    refine ⟨fun i => if i = x then u else v,?_,?_⟩
    · intro p hp
      rw [eq,mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl
      · simp only [↓reduceIte]
        exact give lin cov cap ht (mem_filter.mp px).1 a
      · simp only [ite_eq_right xy.symm]
        exact give lin cov cap ht (mem_filter.mp py).1 c
    · intro p hp q hq e
      simp only [mem_coe,eq,mem_insert,mem_singleton] at hp hq
      grind
  have wx := hf x px
  have wy : f x ∈ helpers Q y := same.symm ▸ hf y py
  obtain ⟨_,a⟩ := start b clean link ok
  exact collision lin b cov sz cap ht clean a hh ht' px py xy eq
    (card_le_one.mpr fun i hi j hj => (force i _ hi wy).trans (force j _ hj wy).symm) wx
    (card_le_one.mpr fun i hi j hj => (force _ i wx hi).symm.trans (force _ j wx hj)) wy
end EFL13M33Three.Outside.Regular.Reserve

module
public import EFL13.M33Three.ReserveBoth
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}

theorem intersection (lin : Linear Q) (xy : x ≠ y) :
    (atPt (tri Q) x ∩ atPt (tri Q) y).card ≤ 1 := by
  apply card_le_one.mpr
  intro X hx Y hy
  obtain ⟨px,qx⟩ := mem_inter.mp hx
  obtain ⟨py,qy⟩ := mem_inter.mp hy
  by_contra ne
  exact xy (card_le_one.mp (lin X (mem_filter.mp (mem_filter.mp px).1).1
    Y (mem_filter.mp (mem_filter.mp py).1).1 ne)
    x (mem_inter.mpr ⟨(mem_filter.mp px).2,(mem_filter.mp py).2⟩)
    y (mem_inter.mpr ⟨(mem_filter.mp qx).2,(mem_filter.mp qy).2⟩))

theorem choose (lin : Linear Q) (b : Balanced Q) :
    ∃ T ∈ tri Q, Clean Q T ∧ ∃ h ∈ high Q, h ∈ T := by
  obtain ⟨x,y,z,xy,xz,yz,he⟩ := card_eq_three.mp b.fours
  let G := fun p => atPt (tri Q) p
  let U := G x ∪ G y ∪ G z
  have large (p) (hp : p ∈ high Q) : 4 ≤ (G p).card := (mem_filter.mp hp).2
  have left : 9 ≤ U.card := by
    have a := large x (by rw [he]; simp)
    have d := large y (by rw [he]; simp)
    have c := large z (by rw [he]; simp)
    have r : (G x ∩ G y).card ≤ 1 := intersection lin xy
    have s : (G x ∩ G z).card ≤ 1 := intersection lin xz
    have t : (G y ∩ G z).card ≤ 1 := intersection lin yz
    have m := card_union_add_card_inter (G x) (G y)
    have n := card_union_add_card_inter (G x ∪ G y) (G z)
    rw [union_inter_distrib_right] at n
    have := card_union_le (G x ∩ G z) (G y ∩ G z)
    unfold U
    omega
  have right : ((low Q 2).biUnion G).card ≤ 6 := by
    have h := card_biUnion_le (s:=low Q 2) (t:=G)
    have eq (p) (hp : p ∈ low Q 2) : (G p).card = 2 := (mem_filter.mp hp).2
    rw [sum_congr rfl eq,sum_const,smul_eq_mul,b.twos] at h
    exact h
  obtain ⟨T,ht,away⟩ := exists_mem_notMem_of_card_lt_card (show ((low Q 2).biUnion G).card < U.card by omega)
  have pick : ∃ h ∈ high Q, T ∈ G h := by
    rw [he]
    simp only [U,mem_union] at ht
    rcases ht with (u|u)|u
    · exact ⟨x,by simp,u⟩
    · exact ⟨y,by simp,u⟩
    · exact ⟨z,by simp,u⟩
  obtain ⟨h,hh,th⟩ := pick
  obtain ⟨tq,ph⟩ := mem_filter.mp th
  refine ⟨T,tq,?_,h,hh,ph⟩
  intro p pt
  by_contra! no
  have := b.lower p
  exact away (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,by omega⟩,mem_filter.mpr ⟨tq,pt⟩⟩)

theorem colour (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (b : Balanced Q) (link : Linked Q) : Colorable Q := by
  by_cases has : ∃ F : Line, F.card = 7 ∧ (withinSet Q F).card = 7
  · obtain ⟨F,seven,plane⟩ := has
    exact Plane.colour lin sz cap t b seven plane
  obtain ⟨T,ht,clean,h,hh,ph⟩ := choose lin b
  exact selection lin b cov sz cap ht clean link hh ph (Plane.remove lin t b has ht h hh ph)

theorem reduce (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (solve : Pivot Q → (125 ≤ energy Q ∨ (Plane.Remaining Q ∧ ¬ Linked Q)) → Colorable Q) :
    Colorable Q := by
  apply Plane.reduce lin sz cov cap t
  intro piv why
  rcases why with big|r
  · exact solve piv (.inl big)
  by_cases link : Linked Q
  · exact colour lin sz cov cap t r.1 link
  exact solve piv (.inr ⟨r,link⟩)
end EFL13M33Three.Outside.Regular.Reserve

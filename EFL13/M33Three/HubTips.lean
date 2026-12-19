module
public import EFL13.M33Three.OneHub
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q S : Family} {h p : Fin 13}

theorem Hub.tips_bound (u : Hub Q h) (lin : Linear Q) (sub : S ⊆ tri Q)
    (crit : Critical S) (five : degree S h = 5) (small : S.card ≤ 12) :
    (tips S h).card ≤ 3 := by
  by_contra! wide
  unfold degree at five
  rw [tri_sub sub] at five
  change (star S h).card = 5 at five
  let f (X : Line) := touch S X \ star S h
  have two (X) (hx : X ∈ tips S h) : 2 ≤ (f X).card := by
    obtain ⟨starX,six⟩ := mem_filter.mp hx
    have le : touch S X ∩ star S h ⊆ (star S h).erase X := by
      intro A ha
      obtain ⟨ax,ast⟩ := mem_inter.mp ha
      exact mem_erase.mpr ⟨(adjacent_data ax).1,ast⟩
    have n := card_le_card le
    rw [card_erase_of_mem starX,five] at n
    have := card_sdiff_add_card_inter (touch S X) (star S h)
    unfold f
    omega
  have dis : Set.PairwiseDisjoint ↑(tips S h) f := by
    intro X hx Y hy ne
    apply disjoint_left.mpr
    intro A ax ay
    obtain ⟨ax,out⟩ := mem_sdiff.mp ax
    have ay := (mem_sdiff.mp ay).1
    have sa := (adjacent_data ax).2
    have miss : h ∉ A := fun ha => out (mem_filter.mpr ⟨sa,ha⟩)
    have six := (u.off lin sub crit sa miss).1
    obtain ⟨sx,xx⟩ := mem_filter.mp hx
    obtain ⟨sy,yy⟩ := mem_filter.mp hy
    obtain ⟨sx,hx⟩ := mem_filter.mp sx
    obtain ⟨sy,hy⟩ := mem_filter.mp sy
    have meet (C) (hc : C ∈ tips S h) : ∃ z ∈ A, z ∈ C := by
      obtain ⟨sc,cc⟩ := mem_filter.mp hc
      obtain ⟨sc,hc⟩ := mem_filter.mp sc
      suffices (A ∩ C).Nonempty by simpa [Finset.Nonempty] using this
      by_cases cx : X = C
      · subst C
        exact (mem_filter.mp (adjacent_sym sx ax)).2
      by_cases cy : Y = C
      · subst C
        exact (mem_filter.mp (adjacent_sym sy ay)).2
      exact crit.square sx sy ne (fun e => miss (e.symm ▸ hc)) ax (arm_adj sc cx hx hc)
        ay (arm_adj sc cy hy hc) six.le xx.le cc.le yy.le
    choose z hz using meet
    have n : (tips S h).card ≤ A.card := by
      apply card_le_card_of_injOn (fun C => if e : C ∈ tips S h then z C e else 0)
      · intro C hc
        change C ∈ tips S h at hc
        simp only [dite_eq_left hc]
        exact (hz C hc).1
      intro C hc D hd eq
      change C ∈ tips S h at hc
      change D ∈ tips S h at hd
      simp only [dite_eq_left hc,dite_eq_left hd] at eq
      by_contra cd
      obtain ⟨sc,hc'⟩ := mem_filter.mp (mem_filter.mp hc).1
      obtain ⟨sd,hd'⟩ := mem_filter.mp (mem_filter.mp hd).1
      have zh := lone_inter lin (sub sc) (sub sd) cd hc' hd' (hz C hc).2 (eq.symm ▸ (hz D hd).2)
      exact miss (zh ▸ (hz C hc).1)
    rw [(mem_filter.mp (sub sa)).2] at n
    omega
  have le : (tips S h).biUnion f ⊆ S \ star S h := by
    intro A ha
    obtain ⟨X,_,hx⟩ := mem_biUnion.mp ha
    obtain ⟨ax,out⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(adjacent_data ax).2,out⟩
  have n := card_le_card le
  rw [card_biUnion dis,card_sdiff_of_subset (show star S h ⊆ S from filter_subset _ _),five] at n
  have b := (sum_le_sum two).trans n
  rw [sum_const,smul_eq_mul] at b
  omega
end EFL13M33Three.Outside.Regular

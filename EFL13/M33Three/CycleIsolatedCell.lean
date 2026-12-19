module
public import EFL13.M33Three.QuadSixCycleGeometry
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset

/-- An isolated exterior vertex in a four-cycle supplies its own occupied
anchor cell. This uses only its layer-one triple. -/
theorem isolated_cell {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    {p : Fin 13} (hpO : p ∈ (A ∪ B)ᶜ)
    (hit : hits (layer Q (A ∪ B)ᶜ 1) p = 1) :
    ∃ (x : ↥(A \ B)) (y : ↥(B \ A)), {x.val,y.val,p} ∈ tri Q := by
  classical
  let O := (A ∪ B)ᶜ
  obtain ⟨T,eq⟩ := card_eq_one.mp hit
  have mem : T ∈ (layer Q O 1).filter (p ∈ ·) := by rw [eq]; exact mem_singleton_self _
  obtain ⟨ht1,hp⟩ := mem_filter.mp mem
  have ht := (mem_filter.mp ht1).1
  have third := (mem_filter.mp ht).2
  have one := (mem_filter.mp ht1).2
  change (O ∩ T).card = 1 at one
  have inO : p ∈ O ∩ T := mem_inter.mpr ⟨hpO,hp⟩
  have only : O ∩ T = {p} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr inO) (by rw [card_singleton]; exact one.le)).symm
  have bound (H : Line) (hq : H ∈ Q) (four : H.card = 4) : (H ∩ T).card ≤ 1 :=
    lin H hq T (mem_filter.mp ht).1 (fun eq => by rw [eq,third] at four; contradiction)
  have side (H : Line) (hq : H ∈ Q) (four : H.card = 4) : ∃ v ∈ T.erase p, v ∉ H := by
    by_contra! h
    have inc : T.erase p ⊆ H ∩ T := fun v hv => mem_inter.mpr ⟨h v hv,mem_of_mem_erase hv⟩
    have le := (card_le_card inc).trans (bound H hq four)
    rw [card_erase_of_mem hp,third] at le
    omega
  have inside {v} (hv : v ∈ T.erase p) : v ∈ A ∪ B := by
    by_contra outside
    have inBoth : v ∈ O ∩ T := mem_inter.mpr ⟨mem_compl.mpr outside,mem_of_mem_erase hv⟩
    rw [only,mem_singleton] at inBoth
    exact (mem_erase.mp hv).1 inBoth
  obtain ⟨x,hx,nxb⟩ := side B hb b
  obtain ⟨y,hy,nya⟩ := side A ha a
  have xa := (mem_union.mp (inside hx)).resolve_right nxb
  have yb := (mem_union.mp (inside hy)).resolve_left nya
  have diff : x ≠ y := fun eq => nya (eq ▸ xa)
  have incl : {x,y,p} ⊆ T := insert_subset (mem_of_mem_erase hx)
    (insert_subset (mem_of_mem_erase hy) (singleton_subset_iff.mpr hp))
  have full : ({x,y,p} : Line) = T := eq_of_subset_of_card_le incl (by
    simp [third,diff,(mem_erase.mp hx).1,(mem_erase.mp hy).1])
  exact ⟨⟨x,mem_sdiff.mpr ⟨xa,nxb⟩⟩,⟨y,mem_sdiff.mpr ⟨yb,nya⟩⟩,full ▸ ht⟩

end EFL13M33Three.Outside

module
public import EFL13.TwoFivesTwoQuads.Normal
@[expose] public section

namespace EFLTwoFivesOneQuad
open Finset EFL13Geometry

def anchorA : Line := {0,1,2,3,4}
def anchorB (apart : Bool) : Line := if apart then {5,6,7,8,9} else {4,5,6,7,8}

private def finishAnchor (apart : Bool) : Fin 13 ≃ Fin 13 :=
  if apart then Equiv.refl _ else Equiv.swap 0 4

private theorem fixedA (apart : Bool) :
    EFLTwoFivesTwoQuads.anchorA.image (finishAnchor apart) = anchorA := by
  revert apart
  decide +kernel

private theorem fixedB (apart : Bool) :
    (EFLTwoFivesTwoQuads.anchorB apart).image (finishAnchor apart) = anchorB apart := by
  revert apart
  decide +kernel

/-- An auxiliary quad fixes enough coordinates to reuse the two-five normalization. -/
theorem normalize_anchors {A B : Line} (a5 : A.card = 5) (b5 : B.card = 5)
    (small : (A ∩ B).card ≤ 1) :
    ∃ apart : Bool, ∃ e : Fin 13 ≃ Fin 13, A.image e = anchorA ∧ B.image e = anchorB apart := by
  have ab := card_sdiff_add_card_inter A B
  have ba := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at ba
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (A \ B).card)
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < (B \ A).card)
  obtain ⟨aA,aB⟩ := mem_sdiff.mp ha
  obtain ⟨bB,bA⟩ := mem_sdiff.mp hb
  have c := card_union_add_card_inter A B
  have enough : 2 ≤ ((A ∪ B)ᶜ).card := by
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨X,hX,h2⟩ := exists_subset_card_eq enough
  obtain ⟨u,v,uv,rfl⟩ := card_eq_two.mp h2
  have nu := mem_compl.mp (hX (mem_insert_self u {v}))
  have nv := mem_compl.mp (hX (mem_insert_of_mem (mem_singleton_self v)))
  have uA : u ∉ A := fun h => nu (mem_union_left _ h)
  have vA : v ∉ A := fun h => nv (mem_union_left _ h)
  have uB : u ∉ B := fun h => nu (mem_union_right _ h)
  have vB : v ∉ B := fun h => nv (mem_union_right _ h)
  have ab' : a ≠ b := fun h => bA (h ▸ aA)
  have au : a ≠ u := fun h => uA (h ▸ aA)
  have av : a ≠ v := fun h => vA (h ▸ aA)
  have bu : b ≠ u := fun h => uB (h ▸ bB)
  have bv : b ≠ v := fun h => vB (h ▸ bB)
  let K : Line := {a,b,u,v}
  have c4 : K.card = 4 := by
    simp [K,card_insert_of_notMem,ab',au,av,bu,bv,uv]
  have ka : K ∩ A = {a} := by ext x; simp [K,aA,bA,uA,vA]
  have kb : K ∩ B = {b} := by ext x; simp [K,aB,bB,uB,vB]
  have outer : K \ (A ∪ B) = {u,v} := by
    ext x
    constructor
    · intro h
      obtain ⟨hx,hn⟩ := mem_sdiff.mp h
      simp only [K,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (hn (mem_union_left _ aA)).elim
      · exact (hn (mem_union_right _ bB)).elim
      · simp
      · simp
    · intro h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl
      · exact mem_sdiff.mpr ⟨by simp [K],nu⟩
      · exact mem_sdiff.mpr ⟨by simp [K],nv⟩
  obtain ⟨apart,e,ea,eb,_⟩ := EFLTwoFivesTwoQuads.standard_triple a5 b5 c4
    (by simp [ka]) (by simp [kb]) (by simp [outer,uv]) small
  refine ⟨apart,e.trans (finishAnchor apart),?_,?_⟩
  · exact (show A.image (e.trans (finishAnchor apart)) = (A.image e).image (finishAnchor apart)
             by rw [image_image]; rfl).trans (ea ▸ fixedA apart)
  · exact (show B.image (e.trans (finishAnchor apart)) = (B.image e).image (finishAnchor apart)
             by rw [image_image]; rfl).trans (eb ▸ fixedB apart)

theorem normalize_fives {Q : Family} (lin : Linear Q) (fives : count Q 5 = 2) :
    ∃ apart : Bool, ∃ e : Fin 13 ≃ Fin 13,
      (Q.filter (·.card = 5)).image (fun L : Line => L.image e) = {anchorA, anchorB apart} := by
  obtain ⟨A,B,nab,f⟩ := card_eq_two.mp fives
  obtain ⟨aq,a5⟩ := mem_filter.mp (f ▸ mem_insert_self A {B})
  obtain ⟨bq,b5⟩ := mem_filter.mp (f ▸ mem_insert_of_mem (mem_singleton_self B))
  obtain ⟨apart,e,ea,eb⟩ := normalize_anchors a5 b5 (lin A aq B bq nab)
  exact ⟨apart,e,by rw [f,image_insert,image_singleton,ea,eb]⟩

end EFLTwoFivesOneQuad

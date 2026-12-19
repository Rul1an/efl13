module
public import EFL13.M33Three.ReciprocalCross
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset BKW
open Outside
set_option maxHeartbeats 3200000
theorem clique60 {H : Family} {L : Line} (five : L.card = 5)
    (g : Ink60) (ok : Proper H g) (unused : ∀ M ∈ H, g M ≠ 12)
    (bound : ∀ x ∈ L, (through H x).card ≤ 4) :
    ∃ f : Ink60, Proper (H ∪ L.powersetCard 2) f := by
  classical
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < L.card by omega)
  let Y := L.erase p
  have four : Y.card = 4 := by unfold Y; rw [card_erase_of_mem hp,five]
  obtain ⟨A,sub,sa⟩ := exists_subset_card_eq (show 2 ≤ Y.card by omega)
  let B := Y \ A
  have sb : B.card = 2 := by unfold B; rw [card_sdiff_of_subset sub,four,sa]
  have sep : Disjoint A B := disjoint_sdiff_self_right
  have div : A ∪ B = Y := union_sdiff_of_subset sub
  have ly : Y ⊆ L := erase_subset _ _
  let G := H ∪ ({A,B} : Family)
  let f (M : Line) := if M ∈ H then g M else (12 : Fin 13)
  have good : Proper G f := by
    intro M m N n ne hit
    unfold f
    split <;> split
    · exact ok _ ‹M ∈ H› _ ‹N ∈ H› ne hit
    · exact unused _ ‹M ∈ H›
    · exact (unused _ ‹N ∈ H›).symm
    next u v =>
      have t := (mem_union.mp m).resolve_left u
      have z := (mem_union.mp n).resolve_left v
      obtain ⟨x,hx⟩ := hit
      simp only [mem_insert,mem_singleton] at t z
      have dis : x ∈ A → x ∈ B → False := fun v => disjoint_left.mp sep v
      simp only [mem_inter] at hx
      grind
  have small (x) : used60 G f x ⊆ insert 12 (used60 H g x) := by
    intro i hi
    obtain ⟨M,m,rfl⟩ := mem_image.mp hi
    by_cases h : M ∈ H
    · exact mem_insert_of_mem (mem_image.mpr ⟨M,mem_filter.mpr ⟨h,(mem_filter.mp m).2⟩,
        (ite_eq_left h).symm⟩)
    exact mem_insert.mpr (.inl (ite_eq_right h))
  have card (x) (hx : x ∈ L) : (used60 H g x).card ≤ 4 := card_image_le.trans (bound x hx)
  have nextRow (x) (hx : x ∈ ({p} : Line)) (y) (hy : y ∈ Y) :
      (used60 G f x ∪ used60 G f y).card + max ({p} : Line).card Y.card ≤ 13 := by
    obtain rfl := mem_singleton.mp hx
    have le := card_le_card (union_subset_union (small x) (small y))
    rw [insert_union,union_insert,insert_idem] at le
    have h := le.trans (card_insert_le _ _)
    have z := card_union_le (used60 H g x) (used60 H g y)
    rw [card_singleton,four]
    have := card x hp
    have := card y (ly hy)
    omega
  have dis : Disjoint ({p} : Line) Y := disjoint_singleton_left.mpr (notMem_erase _ _)
  let K := G ∪ grid60 {p} Y
  obtain ⟨k,pk,keep⟩ := cross60 dis G f good nextRow
  have plus (x) (h : x ∈ Y) :
      used60 K k x ⊆ insert (k {p,x}) (insert 12 (used60 H g x)) := by
    intro i hi
    obtain ⟨M,m,rfl⟩ := mem_image.mp hi
    obtain ⟨u,v⟩ := mem_filter.mp m
    rcases mem_union.mp u with l|l
    · rw [keep M l]
      exact mem_insert_of_mem (small x (mem_image.mpr ⟨M,mem_filter.mpr ⟨l,v⟩,rfl⟩))
    obtain ⟨⟨a,b⟩,ha,rfl⟩ := mem_image.mp l
    obtain rfl := mem_singleton.mp (mem_product.mp ha).1
    have xb : x = b := mem_singleton.mp ((mem_insert.mp v).resolve_left (mem_erase.mp h).1)
    subst b
    exact mem_insert_self _ _
  have last (x) (hx : x ∈ A) (y) (hy : y ∈ B) :
      (used60 K k x ∪ used60 K k y).card + max A.card B.card ≤ 13 := by
    have by' := (mem_sdiff.mp hy).1
    have le := card_le_card (union_subset_union (plus x (sub hx)) (plus y by'))
    rw [insert_union,union_insert,insert_union,union_insert,insert_idem] at le
    have h := le.trans (card_insert_le _ _)
    have i := card_insert_le (k {p,y}) (insert 12 (used60 H g x ∪ used60 H g y))
    have j := card_insert_le 12 (used60 H g x ∪ used60 H g y)
    have z := card_union_le (used60 H g x) (used60 H g y)
    have := card x (ly (sub hx))
    have := card y (ly by')
    rw [sa,sb]
    omega
  obtain ⟨c,pc,_⟩ := cross60 sep K k pk last
  have cover : H ∪ L.powersetCard 2 ⊆ K ∪ grid60 A B := by
    intro M h
    rcases mem_union.mp h with old|q
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ old))
    obtain ⟨inc,two⟩ := mem_powersetCard.mp q
    by_cases m : p ∈ M
    · obtain ⟨x,hx⟩ := card_eq_one.mp (show (M.erase p).card = 1 by rw [card_erase_of_mem m,two])
      have xm := mem_erase.mp (show x ∈ M.erase p by rw [hx];simp)
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(p,x),
        mem_product.mpr ⟨mem_singleton_self _,mem_erase.mpr ⟨xm.1,inc xm.2⟩⟩,by
          change ({p,x} : Line) = M
          rw [← hx,insert_erase m]⟩))
    have my : M ⊆ A ∪ B := by
      rw [div]
      exact fun _ u => mem_erase.mpr ⟨fun e => m (e ▸ u),inc u⟩
    by_cases ma : M ⊆ A
    · have eq := eq_of_subset_of_card_le ma (by omega)
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ (by simp [eq])))
    by_cases mb : M ⊆ B
    · have eq := eq_of_subset_of_card_le mb (by omega)
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ (by simp [eq])))
    obtain ⟨y,ym,ya⟩ := not_subset.mp ma
    obtain ⟨x,xm,xb⟩ := not_subset.mp mb
    have xa := (mem_union.mp (my xm)).resolve_right xb
    have yb := (mem_union.mp (my ym)).resolve_left ya
    have ne : x ≠ y := fun e => xb (e.symm ▸ yb)
    have s : ({x,y} : Line) ⊆ M := insert_subset xm (singleton_subset_iff.mpr ym)
    exact mem_union_right _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨xa,yb⟩,
      show ({x,y} : Line) = M from eq_of_subset_of_card_le s (by rw [two,card_pair ne])⟩)
  exact ⟨c,fun _ l _ m => pc _ (cover l) _ (cover m)⟩
end EFL13M33Three.NineSplit

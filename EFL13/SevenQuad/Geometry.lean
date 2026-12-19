module
public import EFL13.AnchorCapacity
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFLSevenQuads
open Finset EFL13Geometry

/-- Two exterior quads would overuse the six pairs in the complement of the first. -/
theorem exterior_quads_at_most_one {Q : Family} (lin : Linear Q)
    {A : Line} (ha : A ∈ Q) (hA : A.card = 5) (hq : count Q 4 = 7) :
    (Q.filter (fun L => L.card = 4 ∧ Disjoint L A)).card ≤ 1 := by
  classical
  by_contra! h
  let X := Q.filter (fun L => L.card = 4 ∧ Disjoint L A)
  change 1 < X.card at h
  obtain ⟨B,hB⟩ := card_pos.mp (by omega : 0 < X.card)
  have hc := card_erase_of_mem hB
  obtain ⟨C,hC'⟩ := card_pos.mp (by omega : 0 < (X.erase B).card)
  obtain ⟨hCB,hC⟩ := mem_erase.mp hC'
  obtain ⟨bq,b4,bA⟩ := mem_filter.mp hB
  obtain ⟨cq,c4,cA⟩ := mem_filter.mp hC
  let Y := (Q.filter (fun L => L.card = 4)).erase B
  let S : Line := univ \ (A ∪ B)
  have ab : Disjoint A B := bA.symm
  have s4 : S.card = 4 := by
    simp [S, card_sdiff_of_subset (subset_univ _), card_union_of_disjoint ab, hA,b4]
  have cy : C ∈ Y := mem_erase.mpr ⟨hCB,mem_filter.mpr ⟨cq,c4⟩⟩
  have y6 : Y.card = 6 := by
    rw [show Y = (Q.filter (fun L => L.card = 4)).erase B from rfl,
      card_erase_of_mem (mem_filter.mpr ⟨bq,b4⟩)]
    change count Q 4 - 1 = 6
    omega
  have low (L : Line) (hl : L ∈ Y) : 2 ≤ (L ∩ S).card := by
    obtain ⟨hn,hL⟩ := mem_erase.mp hl
    obtain ⟨lq,l4⟩ := mem_filter.mp hL
    have la : L ≠ A := fun e => by rw [e,hA] at l4; omega
    have a1 := lin L lq A ha la
    have b1 := lin L lq B bq hn
    have v := card_union_le (L ∩ A) (L ∩ B)
    have lc := card_sdiff_add_card_inter L (A ∪ B)
    rw [inter_union_distrib_left] at lc
    have e : L ∩ S = L \ (A ∪ B) := by ext x; simp [S]
    rw [e]
    omega
  have c3 : 3 ≤ (C ∩ S).card := by
    have v := lin C cq B bq hCB
    have e : C ∩ A = ∅ := disjoint_iff_inter_eq_empty.mp cA
    have lc := card_sdiff_add_card_inter C (A ∪ B)
    rw [inter_union_distrib_left, e, empty_union] at lc
    have e' : C ∩ S = C \ (A ∪ B) := by ext x; simp [S]
    rw [e']
    omega
  let takePairs (L : Line) := (L ∩ S).powersetCard 2
  have apart : (Y : Set Line).PairwiseDisjoint takePairs := by
    intro L hL M hM hne
    refine disjoint_left.mpr ?_
    intro T hTL hTM
    obtain ⟨subL,t2⟩ := mem_powersetCard.mp hTL
    obtain ⟨subM,_⟩ := mem_powersetCard.mp hTM
    have b := card_le_card (show T ⊆ L ∩ M from fun x hx =>
      mem_inter.mpr ⟨mem_of_mem_inter_left (subL hx),mem_of_mem_inter_left (subM hx)⟩)
    have v := lin L (mem_filter.mp (mem_erase.mp (mem_coe.mp hL)).2).1
      M (mem_filter.mp (mem_erase.mp (mem_coe.mp hM)).2).1 hne
    omega
  have upper : (Y.biUnion takePairs).card ≤ 6 := by
    have sub : Y.biUnion takePairs ⊆ S.powersetCard 2 := by
      intro T hT
      obtain ⟨L,_,hTL⟩ := mem_biUnion.mp hT
      obtain ⟨hs,c⟩ := mem_powersetCard.mp hTL
      exact mem_powersetCard.mpr ⟨hs.trans inter_subset_right,c⟩
    simpa [card_powersetCard,s4,Nat.choose] using card_le_card sub
  have lo : ∑ _L ∈ Y.erase C, 1 ≤ ∑ L ∈ Y.erase C, (takePairs L).card := by
    apply sum_le_sum
    intro L hl
    change 1 ≤ ((L ∩ S).powersetCard 2).card
    rw [card_powersetCard]
    simpa only [show Nat.choose 2 2 = 1 by decide] using Nat.choose_le_choose 2 (low L (mem_of_mem_erase hl))
  have hi : 3 ≤ (takePairs C).card := by
    change 3 ≤ ((C ∩ S).powersetCard 2).card
    rw [card_powersetCard]
    exact Nat.choose_le_choose 2 c3
  rw [card_biUnion apart, ← sum_erase_add _ _ cy] at upper
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_erase_of_mem cy,y6] at lo
  omega

/-- Some anchor point lies on at least two of the seven quads. -/
theorem repeated_anchor {Q : Family} (lin : Linear Q)
    {A : Line} (ha : A ∈ Q) (hA : A.card = 5) (hq : count Q 4 = 7) :
    ∃ B C, B ∈ Q ∧ C ∈ Q ∧ B.card = 4 ∧ C.card = 4 ∧ B ≠ C ∧
      ∃ x ∈ A, x ∈ B ∧ x ∈ C := by
  classical
  let Y := Q.filter (fun L => L.card = 4 ∧ ¬ Disjoint L A)
  have y6 : 6 ≤ Y.card := by
    have h := exterior_quads_at_most_one lin ha hA hq
    have e : (Q.filter (fun L => L.card = 4)).filter (Disjoint · A) =
        Q.filter (fun L => L.card = 4 ∧ Disjoint L A) := by
      ext L
      simp [and_assoc]
    have e' : (Q.filter (fun L => L.card = 4)).filter (fun L => ¬ Disjoint L A) = Y := by
      ext L
      simp [Y,and_assoc]
    have total := card_filter_add_card_filter_not (s := Q.filter (fun L => L.card = 4))
      (p := (Disjoint · A))
    rw [e,e'] at total
    change _ = count Q 4 at total
    omega
  have witness : ∀ L ∈ Y, ∃ x, x ∈ A ∧ x ∈ L := by
    intro L hL
    obtain ⟨x,hxl,hxa⟩ := not_disjoint_iff.mp (mem_filter.mp hL).2.2
    exact ⟨x,hxa,hxl⟩
  choose! f hf using witness
  by_contra hn
  have b : Y.card ≤ A.card := by
    apply card_le_card_of_injOn f
    · exact fun _ h => (hf _ h).1
    · intro B hB C hC he
      by_contra hBC
      obtain ⟨hbq,hb4,_⟩ := mem_filter.mp hB
      obtain ⟨hcq,hc4,_⟩ := mem_filter.mp hC
      exact hn ⟨B,C,hbq,hcq,hb4,hc4,hBC,f B,(hf _ hB).1,(hf _ hB).2,he ▸ (hf _ hC).2⟩
  omega

def baseA : Line := {0,1,2,3,4}
def baseB : Line := {0,5,6,7}
def baseC : Line := {0,8,9,10}

private def tag (A B C : Line) (p x : Fin 13) : Fin 5 :=
  if x = p then 0 else if x ∈ A then 1 else if x ∈ B then 2 else if x ∈ C then 3 else 4

private theorem tag_equiv (f g : Fin 13 → Fin 5)
    (card : ∀ i, (univ.filter fun x => f x = i).card = (univ.filter fun x => g x = i).card) :
    ∃ e : Fin 13 ≃ Fin 13, ∀ x, g (e x) = f x := by
  let ef (i : Fin 5) : {x // f x = i} ≃ {x // x ∈ (univ : Line).filter (fun x => f x = i)} :=
    Equiv.subtypeEquivRight (by simp)
  let eg (i : Fin 5) : {x // g x = i} ≃ {x // x ∈ (univ : Line).filter (fun x => g x = i)} :=
    Equiv.subtypeEquivRight (by simp)
  let E (i : Fin 5) : {x // f x = i} ≃ {x // g x = i} :=
    (ef i).trans ((Finset.equivOfCardEq (card i)).trans (eg i).symm)
  let e : Fin 13 ≃ Fin 13 :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨e, fun x => (E (f x) ⟨x,rfl⟩).property⟩

private theorem inter_eq {A B : Line} (p : Fin 13) (pa : p ∈ A) (pb : p ∈ B)
    (h : (A ∩ B).card ≤ 1) : A ∩ B = {p} := by
  symm
  exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨pa,pb⟩)) (by simpa)

private theorem eq_of_shared {A B : Line} {p x : Fin 13} (h : A ∩ B = {p})
    (hx : x ∈ A) (hy : x ∈ B) : x = p :=
  mem_singleton.mp (h ▸ mem_inter.mpr ⟨hx,hy⟩ : x ∈ ({p} : Line))

private theorem base_relabel {A B C : Line} (hA : A.card = 5) (hB : B.card = 4) (hC : C.card = 4)
    {p : Fin 13} (pa : p ∈ A) (pb : p ∈ B) (pc : p ∈ C)
    (ab : A ∩ B = {p}) (ac : A ∩ C = {p}) (bc : B ∩ C = {p}) :
    ∃ e : Fin 13 ≃ Fin 13, A.image e = baseA ∧ B.image e = baseB ∧ C.image e = baseC := by
  have ea (x) : tag A B C p x = 1 ↔ x ∈ A.erase p := by
    by_cases h : x = p <;> by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
      by_cases hc : x ∈ C <;> simp [tag,h,ha,hb,hc,mem_erase]
  have eb (x) : tag A B C p x = 2 ↔ x ∈ B.erase p := by
    by_cases h : x = p
    · simp [tag,h]
    by_cases ha : x ∈ A
    · have nb : x ∉ B := fun hb => h (eq_of_shared ab ha hb)
      simp [tag,h,ha,nb]
    · by_cases hb : x ∈ B <;> by_cases hc : x ∈ C <;> simp [tag,h,ha,hb,hc]
  have ec (x) : tag A B C p x = 3 ↔ x ∈ C.erase p := by
    by_cases h : x = p
    · simp [tag,h]
    by_cases ha : x ∈ A
    · have nc : x ∉ C := fun hc => h (eq_of_shared ac ha hc)
      simp [tag,h,ha,nc]
    by_cases hb : x ∈ B
    · have nc : x ∉ C := fun hc => h (eq_of_shared bc hb hc)
      simp [tag,h,ha,hb,nc]
    · simp [tag,h,ha,hb]
  have ez (x) : tag A B C p x = 0 ↔ x = p := by
    by_cases h : x = p <;> by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
      by_cases hc : x ∈ C <;> simp [tag,h,ha,hb,hc]
  have eo (x) : tag A B C p x = 4 ↔ x ∉ A ∪ B ∪ C := by
    by_cases h : x = p
    · subst x
      simp [tag,pa]
    · by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
        by_cases hc : x ∈ C <;> simp [tag,h,ha,hb,hc]
  have compl : (A ∪ B ∪ C).card = 11 := by
    have e : (A ∪ B) ∩ C = {p} := by
      ext x
      constructor
      · intro hx
        obtain ⟨hab,hc⟩ := mem_inter.mp hx
        rcases mem_union.mp hab with h | h
        · exact ac ▸ mem_inter.mpr ⟨h,hc⟩
        · exact bc ▸ mem_inter.mpr ⟨h,hc⟩
      · intro hx
        have h := mem_inter.mp (ac.symm ▸ hx)
        exact mem_inter.mpr ⟨mem_union_left _ h.1,h.2⟩
    have h := card_union_add_card_inter A B
    have h' := card_union_add_card_inter (A ∪ B) C
    simp only [ab,e,hA,hB,hC,card_singleton] at h h'
    omega
  have counts (i : Fin 5) : (univ.filter fun x => tag A B C p x = i).card =
      (univ.filter fun x => tag baseA baseB baseC 0 x = i).card := by
    fin_cases i
    · change (univ.filter fun x => tag A B C p x = 0).card =
        (univ.filter fun x => tag baseA baseB baseC 0 x = 0).card
      rw [show (univ.filter fun x => tag A B C p x = 0) = {p} by ext x; simp [ez]]
      rw [card_singleton]
      decide
    · change (univ.filter fun x => tag A B C p x = 1).card =
        (univ.filter fun x => tag baseA baseB baseC 0 x = 1).card
      rw [show (univ.filter fun x => tag A B C p x = 1) = A.erase p by ext x; simp [ea]]
      rw [card_erase_of_mem pa,hA]
      decide
    · change (univ.filter fun x => tag A B C p x = 2).card =
        (univ.filter fun x => tag baseA baseB baseC 0 x = 2).card
      rw [show (univ.filter fun x => tag A B C p x = 2) = B.erase p by ext x; simp [eb]]
      rw [card_erase_of_mem pb,hB]
      decide
    · change (univ.filter fun x => tag A B C p x = 3).card =
        (univ.filter fun x => tag baseA baseB baseC 0 x = 3).card
      rw [show (univ.filter fun x => tag A B C p x = 3) = C.erase p by ext x; simp [ec]]
      rw [card_erase_of_mem pc,hC]
      decide
    · change (univ.filter fun x => tag A B C p x = 4).card =
        (univ.filter fun x => tag baseA baseB baseC 0 x = 4).card
      rw [show (univ.filter fun x => tag A B C p x = 4) = univ \ (A ∪ B ∪ C) by
           ext x; simp [eo]]
      rw [card_sdiff_of_subset (subset_univ _),compl]
      decide
  obtain ⟨e,he⟩ := tag_equiv _ _ counts
  have ma (x) : x ∈ A ↔ tag A B C p x = 0 ∨ tag A B C p x = 1 := by
    rw [ez,ea]
    by_cases h : x = p
    · subst x
      simp [pa]
    · simp [mem_erase,h]
  have mb (x) : x ∈ B ↔ tag A B C p x = 0 ∨ tag A B C p x = 2 := by
    rw [ez,eb]
    by_cases h : x = p
    · subst x
      simp [pb]
    · simp [mem_erase,h]
  have mc (x) : x ∈ C ↔ tag A B C p x = 0 ∨ tag A B C p x = 3 := by
    rw [ez,ec]
    by_cases h : x = p
    · subst x
      simp [pc]
    · simp [mem_erase,h]
  have ra : ∀ x, x ∈ baseA ↔ tag baseA baseB baseC 0 x = 0 ∨ tag baseA baseB baseC 0 x = 1 :=
    by decide
  have rb : ∀ x, x ∈ baseB ↔ tag baseA baseB baseC 0 x = 0 ∨ tag baseA baseB baseC 0 x = 2 :=
    by decide
  have rc : ∀ x, x ∈ baseC ↔ tag baseA baseB baseC 0 x = 0 ∨ tag baseA baseB baseC 0 x = 3 :=
    by decide
  refine ⟨e,?_ ,?_ ,?_⟩
  · ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [mem_image,ra,he,← ma]
    simp
  · ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [mem_image,rb,he,← mb]
    simp
  · ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [mem_image,rc,he,← mc]
    simp

theorem standard_base {Q : Family} (lin : Linear Q)
    {A : Line} (ha : A ∈ Q) (hA : A.card = 5) (hq : count Q 4 = 7) :
    ∃ e : Fin 13 ≃ Fin 13, A.image e = baseA ∧
      baseB ∈ (Q.filter (·.card = 4)).image (·.image e) ∧
      baseC ∈ (Q.filter (·.card = 4)).image (·.image e) := by
  obtain ⟨B,C,hb,hc,hB,hC,nbc,p,pa,pb,pc⟩ := repeated_anchor lin ha hA hq
  have nab : A ≠ B := fun h => by rw [h,hB] at hA; omega
  have nac : A ≠ C := fun h => by rw [h,hC] at hA; omega
  obtain ⟨e,ar,br,cr⟩ :=
    base_relabel hA hB hC pa pb pc (inter_eq p pa pb (lin A ha B hb nab))
      (inter_eq p pa pc (lin A ha C hc nac)) (inter_eq p pb pc (lin B hb C hc nbc))
  exact ⟨e,ar,mem_image.mpr ⟨B,mem_filter.mpr ⟨hb,hB⟩,br⟩,
    mem_image.mpr ⟨C,mem_filter.mpr ⟨hc,hC⟩,cr⟩⟩

end EFLSevenQuads

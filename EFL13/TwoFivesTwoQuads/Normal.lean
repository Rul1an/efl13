module
public import EFL13.SkNormal
public import EFL13.Geometry
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFLTwoFivesTwoQuads
open Finset EFL13Geometry

def anchorA : Line := {0,1,2,3,4}
def anchorB (apart : Bool) : Line := if apart then {5,6,7,8,9} else {0,5,6,7,8}
def baseQuad (apart : Bool) : Line := if apart then {0,5,10,11} else {1,5,9,10}

private def tag (A B K : Line) (x : Fin 13) : Fin 8 :=
  if x ∈ A then
    if x ∈ B then if x ∈ K then 7 else 6
    else if x ∈ K then 5 else 4
  else if x ∈ B then if x ∈ K then 3 else 2
  else if x ∈ K then 1 else 0

private theorem tag_equiv (f g : Fin 13 → Fin 8)
    (card : ∀ i, (univ.filter fun x => f x = i).card = (univ.filter fun x => g x = i).card) :
    ∃ e : Fin 13 ≃ Fin 13, ∀ x, g (e x) = f x := by
  let ef (i : Fin 8) : {x // f x = i} ≃ {x // x ∈ (univ : Line).filter (fun x => f x = i)} :=
    Equiv.subtypeEquivRight (by simp)
  let eg (i : Fin 8) : {x // g x = i} ≃ {x // x ∈ (univ : Line).filter (fun x => g x = i)} :=
    Equiv.subtypeEquivRight (by simp)
  let E (i : Fin 8) : {x // f x = i} ≃ {x // g x = i} :=
    (ef i).trans ((Finset.equivOfCardEq (card i)).trans (eg i).symm)
  let e : Fin 13 ≃ Fin 13 :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨e, fun x => (E (f x) ⟨x,rfl⟩).property⟩

private theorem parts {A B K : Line} (a5 : A.card = 5) (b5 : B.card = 5)
    (k4 : K.card = 4) (ka : (K ∩ A).card ≤ 1) (kb : (K ∩ B).card ≤ 1)
    (h2 : (K \ (A ∪ B)).card = 2) (d : (A ∩ B).card ≤ 1) :
    ∀ i, (univ.filter fun x => tag A B K x = i).card =
      (![1+(A ∩ B).card,2,4-(A ∩ B).card,1,4-(A ∩ B).card,1,(A ∩ B).card,0] : Fin 8 → ℕ) i := by
  obtain ⟨o,ho⟩ := card_pos.mp (by omega : 0 < (K \ (A ∪ B)).card)
  obtain ⟨a,b,t,ha,hab,hb,hba,htA,htB,hto,kEq⟩ := EFLSK.quad_points k4 ka kb h2 ho
  have oa : o ∉ A := fun h => (mem_sdiff.mp ho).2 (mem_union_left _ h)
  have ob : o ∉ B := fun h => (mem_sdiff.mp ho).2 (mem_union_right _ h)
  have Aone : A ∩ K = {a} := by
    ext x; simp [kEq,ha,hba,oa,htA]
  have Bone : B ∩ K = {b} := by
    ext x; simp [kEq,hb,hab,ob,htB]
  have none : (A ∩ B) ∩ K = ∅ := by
    ext x
    simp only [mem_inter,notMem_empty,iff_false]
    rintro ⟨⟨xa,xb⟩,xk⟩
    have e : x = b := mem_singleton.mp (Bone ▸ mem_inter.mpr ⟨xb,xk⟩)
    exact hba (e ▸ xa)
  have ca : ((A \ B) \ K).card = 4-(A ∩ B).card := by
    have e : (A \ B) ∩ K = {a} := by
      ext x; simp [kEq,ha,hab,hba,oa,htA]
    have := card_sdiff_add_card_inter A B
    have h := card_sdiff_add_card_inter (A \ B) K
    rw [e,card_singleton] at h
    omega
  have cb : ((B \ A) \ K).card = 4-(A ∩ B).card := by
    have e : (B \ A) ∩ K = {b} := by
      ext x; simp [kEq,hb,hab,hba,ob,htB]
    have e' : (B ∩ A).card = (A ∩ B).card := by rw [inter_comm]
    have := card_sdiff_add_card_inter B A
    have h := card_sdiff_add_card_inter (B \ A) K
    rw [e,card_singleton] at h
    omega
  have c0 : ((univ : Line) \ (A ∪ B ∪ K)).card = 1+(A ∩ B).card := by
    have c := card_union_add_card_inter A B
    have h := card_sdiff_add_card_inter K (A ∪ B)
    have h' := card_union_add_card_inter K (A ∪ B)
    rw [union_comm (A ∪ B) K,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have c6 : ((A ∩ B) \ K).card = (A ∩ B).card := by
    have h := card_sdiff_add_card_inter (A ∩ B) K
    rw [none,card_empty] at h
    omega
  intro i
  fin_cases i
  · have eq : (univ.filter fun x => tag A B K x = 0) = univ \ (A ∪ B ∪ K) := by
      ext x
      simp only [mem_filter,mem_univ,true_and]
      by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases k : x ∈ K <;> simp [tag,a,b,k]
    change (univ.filter fun x => tag A B K x = 0).card = 1+_
    rw [eq,c0]
  · have eq : (univ.filter fun x => tag A B K x = 1) = K \ (A ∪ B) := by
      ext x
      simp only [mem_filter,mem_univ,true_and]
      by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases k : x ∈ K <;> simp [tag,a,b,k]
    change (univ.filter fun x => tag A B K x = 1).card = 2
    rw [eq,h2]
  · have eq : (univ.filter fun x => tag A B K x = 2) = (B \ A) \ K := by
      ext x
      simp only [mem_filter,mem_univ,true_and]
      by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases k : x ∈ K <;> simp [tag,a,b,k]
    change (univ.filter fun x => tag A B K x = 2).card = 4-_
    rw [eq,cb]
  · have eq : (univ.filter fun x => tag A B K x = 3) = {b} := by
      ext x
      have step : tag A B K x = 3 ↔ x ∈ (B \ A) ∩ K := by
        by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases k : x ∈ K <;> simp [tag,a,b,k]
      simp only [mem_filter,mem_univ,true_and,step]
      simp [kEq,hb,hab,hba,ob,htB]
    change (univ.filter fun x => tag A B K x = 3).card = 1
    rw [eq,card_singleton]
  · have eq : (univ.filter fun x => tag A B K x = 4) = (A \ B) \ K := by
      ext x
      simp only [mem_filter,mem_univ,true_and]
      by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases k : x ∈ K <;> simp [tag,a,b,k]
    change (univ.filter fun x => tag A B K x = 4).card = 4-_
    rw [eq,ca]
  · have eq : (univ.filter fun x => tag A B K x = 5) = {a} := by
      ext x
      have step : tag A B K x = 5 ↔ x ∈ (A \ B) ∩ K := by
        by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases k : x ∈ K <;> simp [tag,a,b,k]
      simp only [mem_filter,mem_univ,true_and,step]
      simp [kEq,ha,hab,hba,oa,htA]
    change (univ.filter fun x => tag A B K x = 5).card = 1
    rw [eq,card_singleton]
  · have eq : (univ.filter fun x => tag A B K x = 6) = (A ∩ B) \ K := by
      ext x
      simp only [mem_filter,mem_univ,true_and]
      by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases k : x ∈ K <;> simp [tag,a,b,k]
    change (univ.filter fun x => tag A B K x = 6).card = (A ∩ B).card
    rw [eq,c6]
  · have eq : (univ.filter fun x => tag A B K x = 7) = (A ∩ B) ∩ K := by
      ext x
      simp only [mem_filter,mem_univ,true_and]
      by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases k : x ∈ K <;> simp [tag,a,b,k]
    change (univ.filter fun x => tag A B K x = 7).card = 0
    rw [eq,none,card_empty]

private theorem partA (A B K : Line) (x : Fin 13) :
    x ∈ A ↔ 4 ≤ (tag A B K x).val := by
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases k : x ∈ K <;> simp [tag,a,b,k]

private theorem partB (A B K : Line) (x : Fin 13) :
    x ∈ B ↔ 2 ≤ (tag A B K x).val % 4 := by
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases k : x ∈ K <;> simp [tag,a,b,k]

private theorem partK (A B K : Line) (x : Fin 13) :
    x ∈ K ↔ (tag A B K x).val % 2 = 1 := by
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases k : x ∈ K <;> simp [tag,a,b,k]

theorem standard_triple {A B K : Line} (a5 : A.card = 5) (b5 : B.card = 5)
    (k4 : K.card = 4) (ka : (K ∩ A).card ≤ 1) (kb : (K ∩ B).card ≤ 1)
    (h2 : (K \ (A ∪ B)).card = 2) (d : (A ∩ B).card ≤ 1) :
    ∃ apart : Bool, ∃ e : Fin 13 ≃ Fin 13,
      A.image e = anchorA ∧ B.image e = anchorB apart ∧ K.image e = baseQuad apart := by
  let apart := decide ((A ∩ B).card = 0)
  have hc : ∀ i, (univ.filter fun x => tag A B K x = i).card =
      (univ.filter fun x => tag anchorA (anchorB apart) (baseQuad apart) x = i).card := by
    intro i
    rw [parts a5 b5 k4 ka kb h2 d]
    by_cases h : (A ∩ B).card = 0
    · simp only [apart,h,decide_true]
      revert i
      decide
    · have h' : (A ∩ B).card = 1 := by omega
      simp only [apart,h']
      revert i
      decide
  obtain ⟨e,he⟩ := tag_equiv _ _ hc
  refine ⟨apart,e,?_,?_,?_⟩
  · ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [partA anchorA (anchorB apart) (baseQuad apart),he,← partA A B K,mem_image]
    simp
  · ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [partB anchorA (anchorB apart) (baseQuad apart),he,← partB A B K,mem_image]
    simp
  · ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [partK anchorA (anchorB apart) (baseQuad apart),he,← partK A B K,mem_image]
    simp

theorem standard_base {Q : Family} (lin : Linear Q)
    (fives : count Q 5 = 2) (quads : count Q 4 = 2) :
    ∃ apart : Bool, ∃ e : Fin 13 ≃ Fin 13,
      (Q.filter (·.card = 5)).image (fun L : Line => L.image e) = {anchorA, anchorB apart} ∧
      baseQuad apart ∈ (Q.filter (·.card = 4)).image (fun L : Line => L.image e) := by
  classical
  obtain ⟨A,B,nab,f⟩ := card_eq_two.mp fives
  obtain ⟨aq,a5⟩ := mem_filter.mp (f ▸ mem_insert_self A {B})
  obtain ⟨bq,b5⟩ := mem_filter.mp (f ▸ mem_insert_of_mem (mem_singleton_self B))
  let P := Q.filter (·.card = 4)
  have shp (K : Line) (hK : K ∈ P) : K.card = 4 ∧ (K ∩ A).card ≤ 1 ∧ (K ∩ B).card ≤ 1 := by
    obtain ⟨kq,k4⟩ := mem_filter.mp hK
    have na : K ≠ A := fun h => by rw [h,a5] at k4; omega
    have nb : K ≠ B := fun h => by rw [h,b5] at k4; omega
    exact ⟨k4, lin K kq A aq na, lin K kq B bq nb⟩
  have lin' : Linear P := fun X hx Y hy ne => lin X (mem_filter.mp hx).1 Y (mem_filter.mp hy).1 ne
  obtain ⟨K,L,ne,pair⟩ := card_eq_two.mp quads
  have hk : K ∈ P := by
    change K ∈ Q.filter (·.card = 4)
    rw [pair]
    simp
  have hl : L ∈ P := by
    change L ∈ Q.filter (·.card = 4)
    rw [pair]
    simp
  have cA := lin A aq B bq nab
  have a2 := EFLSK.outer_two shp hk
  have b2 := EFLSK.outer_two shp hl
  have out4 : ((A ∪ B)ᶜ).card ≤ 4 := by
    have h := card_union_add_card_inter A B
    rw [card_compl,Fintype.card_fin]
    omega
  have il := EFLSK.outer_meet (A := A) (B := B) lin' hk hl ne
  have v := card_union_add_card_inter (K \ (A ∪ B)) (L \ (A ∪ B))
  have w := card_le_card (union_subset (EFLSK.outer_sub A B K) (EFLSK.outer_sub A B L))
  obtain ⟨M,hm,hM⟩ : ∃ M ∈ P, (M \ (A ∪ B)).card = 2 := by
    by_cases e : (K \ (A ∪ B)).card = 2
    · exact ⟨K,hk,e⟩
    · exact ⟨L,hl,by omega⟩
  obtain ⟨k4,ka,kb⟩ := shp M hm
  obtain ⟨apart,e,ae,be,me⟩ := standard_triple a5 b5 k4 ka kb hM cA
  exact ⟨apart,e, by rw [f,image_insert,image_singleton,ae,be], mem_image.mpr ⟨M,hm,me⟩⟩

end EFLTwoFivesTwoQuads

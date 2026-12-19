module
public import EFL13.M33Three.QuadSixABCells
public import EFL13.M33Three.QuadSixABLabels
public import EFL13.M33Three.QuadSixABIndices
public import EFL13.M33Three.QuadSixABExact
@[expose] public section

namespace EFL13M33Three.SixAB
open EFL13M33Stars EFL13Geometry EFL13Completion EFL13RankSixCatalogue Outside Finset

def cell (a b : Fin 3) : Fin 9 := ⟨3*a.val+b.val,by omega⟩
private theorem unpack_cell : ∀ a b c d : Fin 3, cell a b = cell c d → a=c ∧ b=d := by decide +kernel
private def tripleMask (k i : Nat) := mask (k/3) ||| mask (4+k%3) ||| mask (7+i)
private theorem template : ∀ (a b : Fin 3) (i : Fin 6),
    {leftPt a,rightPt b,outsidePt i} = line (tripleMask (cell a b).val i.val) := by decide +kernel

/-- Turn the occupied physical anchor cells into eight specified catalogue lines. -/
theorem six_ab_normal_form {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (six : count Q 3 = 6)
    (layerEq : tri Q = layer Q (A ∪ B)ᶜ 1) (deg : ∀ p ∈ (A ∪ B)ᶜ, degree Q p = 1) :
    ∃ j ∈ codes, ∃ σ : Equiv.Perm (Fin 13),
      permFamily σ (insert A (insert B (tri Q))) = decoded (anchors j) := by
  classical
  let O := (A ∪ B)ᶜ
  obtain ⟨f,grams⟩ := six_ab_cells lin ha hb a b layerEq deg
  have ab := card_sdiff_add_card_inter A B
  have ba := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at ba
  let l := (A \ B).equivFinOfCardEq (show (A \ B).card = 3 by omega)
  let r := (B \ A).equivFinOfCardEq (show (B \ A).card = 3 by omega)
  let g : ↥O ↪ Fin 9 := ⟨fun p => cell (l (f p).1) (r (f p).2),by
    intro p q eq
    obtain ⟨left,right⟩ := unpack_cell _ _ _ _ eq
    exact f.injective (Prod.ext (l.injective left) (r.injective right))⟩
  have osize := (layer_facts lin ha hb a b meet).2.2.2
  obtain ⟨j,hj,e,entries⟩ := index_exterior (X := ↥O) (by simpa only [Fintype.card_coe] using osize) g
  obtain ⟨σ,qa,qb,la,rb,op⟩ := label_quads a b meet l r e
  have incl : permFamily σ (insert A (insert B (tri Q))) ⊆ decoded (anchors j) := by
    intro L hL
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hL
    rcases mem_insert.mp ht with eq | ht
    · subst T; rw [qa]; exact mem_image.mpr ⟨15,List.mem_toFinset.mpr (by simp [anchors]),rfl⟩
    rcases mem_insert.mp ht with eq | ht
    · subst T; rw [qb]; exact mem_image.mpr ⟨120,List.mem_toFinset.mpr (by simp [anchors]),rfl⟩
    obtain ⟨p,rfl⟩ := (grams T).mp ht
    have hc : tripleMask (g p).val (e p).val ∈ anchors j :=
      List.mem_append_right _ (List.mem_map.mpr ⟨_,entries p,rfl⟩)
    apply mem_image.mpr
    refine ⟨_,List.mem_toFinset.mpr hc,?_⟩
    simp only [map_insert,map_singleton,Equiv.coe_toEmbedding,la,rb,op]
    exact (template _ _ _).symm
  have abne : A ≠ B := by intro eq; rw [eq,inter_self,b] at meet; contradiction
  have outA : A ∉ tri Q := fun h => by have := (mem_filter.mp h).2; omega
  have outB : B ∉ tri Q := fun h => by have := (mem_filter.mp h).2; omega
  have num : (tri Q).card = 6 := six
  have len : (cells j).length = 6 := beq_iff_eq.mp (List.mem_filter.mp hj).2
  have card : (permFamily σ (insert A (insert B (tri Q)))).card = 8 := by
    rw [permFamily,card_image_of_injective _ (map_injective _)]
    simp [abne,outA,outB,num]
  refine ⟨j,hj,σ,eq_of_subset_of_card_le incl ?_⟩
  rw [card]
  calc
    (decoded (anchors j)).card ≤ (anchors j).toFinset.card := card_image_le
    _ ≤ (anchors j).length := List.toFinset_card_le _
    _ = 8 := by simp [anchors,len]

theorem colour_exception {Q : Family} (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (two : count Q 4 = 2) {A B : Line} (ha : A ∈ Q) (hb : B ∈ Q)
    (a : A.card = 4) (b : B.card = 4) (meet : (A ∩ B).card = 1)
    (six : count Q 3 = 6) (layerEq : tri Q = layer Q (A ∪ B)ᶜ 1)
    (deg : ∀ p ∈ (A ∪ B)ᶜ, degree Q p = 1) : Colorable Q := by
  obtain ⟨j,hj,σ,map_eq⟩ := six_ab_normal_form lin ha hb a b meet six layerEq deg
  apply after_renumbering hj σ map_eq Q lin sz (insert_subset ha (insert_subset hb (filter_subset _ _))) _ six
  have abne : A ≠ B := by intro eq; rw [eq,inter_self,b] at meet; contradiction
  have small : ({A,B} : Family) ⊆ Q.filter (fun L => L.card = 4) :=
    insert_subset (mem_filter.mpr ⟨ha,a⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb,b⟩))
  have all := eq_of_subset_of_card_le small (by change count Q 4 ≤ _; simp [abne,two])
  intro L hl hi
  have hL : L ∈ Q.filter (fun N => N.card = 4) := mem_filter.mpr ⟨hl,by have := cap L hl; omega⟩
  rw [← all] at hL
  rcases mem_insert.mp hL with eq | h
  · exact mem_insert.mpr (Or.inl eq)
  · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (mem_singleton.mp h)))

end EFL13M33Three.SixAB

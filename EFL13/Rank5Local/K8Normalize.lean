module
public import EFL13.Rank5Local.K8Rows
public import EFL13.R6.Brug
public import Mathlib.Data.Fin.Tuple.Sort
@[expose] public section

namespace EFLK8Rows
open Finset LL EFLK8Star EFL13RankSixCatalogue

def low (i : Fin 4) : P := ⟨i.val,by omega⟩
def fixed : Line := insert 4 (univ.image low)

private def withLast (f : Fin 4 → P) (u : P) : Fin 4 ⊕ Unit → P := Sum.elim f (fun _ => u)

private theorem withLast_inj {f : Fin 4 → P} {u : P}
    (hi : Function.Injective f) (ne : ∀ i, f i ≠ u) : Function.Injective (withLast f u) := by
  rintro (i | ⟨⟩) (j | ⟨⟩) h
  · exact congrArg Sum.inl (hi h)
  · exact (ne i h).elim
  · exact (ne j h.symm).elim
  · rfl

theorem orderedLabels (F : Finset Line) {L : Line} (five : L.card = 5)
    (u : P) (hu : u ∈ L) :
    ∃ p : Equiv.Perm P, fixed.map p.toEmbedding = L ∧ p 4 = u ∧
      Monotone (fun i : Fin 4 => (row F L (p (low i))).card) := by
  classical
  let T := L.erase u
  have four : T.card = 4 := by simp [T,card_erase_of_mem hu,five]
  let e := (T.equivFinOfCardEq four).symm
  let key (i : Fin 4) := (row F L (e i).val).card
  let sorted := (Tuple.sort key).trans e
  let f (i : Fin 4) := (sorted i).val
  have fi : Function.Injective f := Subtype.val_injective.comp sorted.injective
  have fn' (i : Fin 4) : f i ≠ u := (mem_erase.mp (sorted i).property).1
  have li : Function.Injective low := fun _ _ h => Fin.ext (congrArg (fun z : P => z.val) h)
  have ln' (i : Fin 4) : low i ≠ 4 := by
    intro h
    have := congrArg Fin.val h
    change i.val = 4 at this
    omega
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair _ _
    (withLast_inj li ln') (withLast_inj fi fn')
  have hp4 : p 4 = u := hp (.inr ())
  have hpi (i : Fin 4) : p (low i) = f i := hp (.inl i)
  refine ⟨p,eq_of_subset_of_card_le ?_ ?_,hp4,?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
    rcases mem_insert.mp hz with rfl | hz
    · exact hp4 ▸ hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    rw [Equiv.coe_toEmbedding,hpi]
    exact (mem_erase.mp (sorted i).property).2
  · rw [five,card_map]
    decide +kernel
  · simp_rw [hpi]
    exact Tuple.monotone_sort key

private theorem mem_perm (p : Equiv.Perm P) (F : Finset Line) (B : Line) :
    B.map p.toEmbedding ∈ permFamily p F ↔ B ∈ F := by
  constructor
  · intro h
    obtain ⟨C,hc,e⟩ := mem_image.mp h
    exact map_injective _ e ▸ hc
  · intro h
    exact mem_image.mpr ⟨B,h,rfl⟩

theorem map_rows (p : Equiv.Perm P) (F : Finset Line) (L : Line) (a : P) :
    (row F L a).image (fun B => B.map p.toEmbedding) =
      row (permFamily p F) (L.map p.toEmbedding) (p a) := by
  ext B
  obtain ⟨C,rfl⟩ : ∃ C : Line, C.map p.toEmbedding = B := by
    exact ⟨B.map p.symm.toEmbedding,by simp [map_map]⟩
  have images : C.map p.toEmbedding ∈ (row F L a).image (fun B => B.map p.toEmbedding) ↔
      C ∈ row F L a := by
    constructor
    · rintro h
      obtain ⟨D,hd,e⟩ := mem_image.mp h
      exact map_injective _ e ▸ hd
    · exact fun h => mem_image.mpr ⟨_,h,rfl⟩
  rw [images]
  simp only [row,edges,mem_filter,mem_powersetCard,card_map]
  have sub : C.map p.toEmbedding ⊆ univ \ L.map p.toEmbedding ↔ C ⊆ univ \ L := by
    simp only [subset_iff,mem_sdiff,mem_univ,true_and]
    constructor
    · intro h x hx hl
      exact h (mem_map.mpr ⟨x,hx,rfl⟩) (mem_map.mpr ⟨x,hl,rfl⟩)
    · intro h x hx hl
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      obtain ⟨z,hz,eq⟩ := mem_map.mp hl
      exact h hy (p.injective eq ▸ hz)
  rw [sub]
  have ins : insert (p a) (C.map p.toEmbedding) = (insert a C).map p.toEmbedding := by simp
  rw [ins,mem_perm]

theorem perm_pairs (p : Equiv.Perm P) (F : Finset Line) (L : Line) (pairs : pairSystem F L)
    (g : Space F) (hl : L ∈ F) : pairSystem (permFamily p F) (L.map p.toEmbedding) := by
  intro M hm
  obtain ⟨fm,ne,big⟩ : M ∈ permFamily p F ∧ M ≠ L.map p.toEmbedding ∧ 2 ≤ (M \ L.map p.toEmbedding).card := by
    refine ⟨?_,?_,two_sdiff (EFL13R6Brug.space_perm p g) hm⟩
    · exact (mem_union.mp hm).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
    · intro eq
      have h := two_sdiff (EFL13R6Brug.space_perm p g) hm
      simp [eq] at h
  obtain ⟨B,bf,rfl⟩ := mem_image.mp fm
  have diff : B.map p.toEmbedding \ L.map p.toEmbedding = (B \ L).map p.toEmbedding := (Finset.map_sdiff (f := p.toEmbedding) B L).symm
  rw [diff,card_map] at big ⊢
  have hp : B ∈ Hp F L := mem_filter.mpr ⟨bf,.inr big⟩
  rcases hp_cases hp with rfl | an | ou
  · exact (ne rfl).elim
  · exact pairs _ (mem_union_left _ an)
  · exact pairs _ (mem_union_right _ ou)

end EFLK8Rows

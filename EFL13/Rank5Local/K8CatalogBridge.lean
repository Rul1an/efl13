module
public import EFL13.Rank5Local.K8Encode
@[expose] public section

namespace EFLK8Rows
open Finset LL EFLK8Star EFL13RankSixCatalogue EFLMask Encode

def bits (ms : List Nat) (i : Fin 4) := decode 28 (ms[i.val]?.getD 0)

/-- Exactly the conditions on matching masks before the quotient by exterior permutations. -/
structure Admissible (ms : List Nat) : Prop where
  length : ms.length = 4
  bounded : ∀ i : Fin 4, ms[i.val]?.getD 0 < 2^28
  positive : ∀ i, (bits ms i).Nonempty
  sorted : Monotone (fun i => (bits ms i).card)
  matching : ∀ a i, i ∈ bits ms a → ∀ j ∈ bits ms a, i ≠ j → Disjoint (block i) (block j)
  separate : ∀ a b, a ≠ b → Disjoint (bits ms a) (bits ms b)

private theorem bitsOf (F : Finset Line) (a : Fin 4) :
    bits (pack F) a = univ.filter (fun i : Fin 28 => block i ∈ row F fixed (low a)) := by
  simp only [bits,pack,List.getElem?_ofFn,Fin.is_lt,↓reduceDIte,Option.getD_some,decode_mask]

theorem blocksInj : Function.Injective block := by decide +kernel

theorem rowBits (F : Finset Line) (a : Fin 4) :
    (bits (pack F) a).image block = row F fixed (low a) := by
  rw [bitsOf]
  ext B
  constructor
  · intro hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp hi).2
  · intro br
    have eq : EFLK8Rows.edges fixed = univ.image block := by decide +kernel
    obtain ⟨i,_,rfl⟩ := mem_image.mp (eq ▸ (mem_filter.mp br).1)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,br⟩,rfl⟩

theorem legal (g : Space F)
    (positive : ∀ i : Fin 4, (row F fixed (low i)).Nonempty)
    (sorted : Monotone (fun i : Fin 4 => (row F fixed (low i)).card)) : Admissible (pack F) := by
  have al (i : Fin 4) : low i ∈ fixed := mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  have size (i : Fin 4) : (bits (pack F) i).card = (row F fixed (low i)).card := by
    rw [← rowBits F i,card_image_of_injective _ blocksInj]
  have marked (i : Fin 4) (j : Fin 28) (h : j ∈ bits (pack F) i) : block j ∈ row F fixed (low i) :=
    by
      rw [bitsOf] at h
      exact (mem_filter.mp h).2
  refine ⟨by simp [pack],?_,?_,?_,?_,?_⟩
  · intro i
    simpa only [pack,List.getElem?_ofFn,Fin.is_lt,↓reduceDIte,Option.getD_some] using mask_lt (univ.filter (fun j : Fin 28 => block j ∈ row F fixed (low i)))
  · intro i
    apply card_pos.mp
    rw [size]
    exact card_pos.mpr (positive i)
  · intro i j ij
    simp only [size]
    exact sorted ij
  · intro a i hi j hj ne
    exact EFLK8Rows.matching g (al a) (marked a i hi) (marked a j hj) (blocksInj.ne ne)
  · intro a b ne
    refine disjoint_left.mpr (fun j ha hb => ?_)
    have ab : low a ≠ low b := fun eq => ne (Fin.ext (congrArg (fun z : P => z.val) eq))
    exact disjoint_left.mp (EFLK8Rows.separate g (al a) (al b) ab) (marked a j ha) (marked b j hb)

/-- Normalization of each actual family into four ordered masks, including its line set. -/
theorem orderedGeometry (g : Space F) (hl : L ∈ F) (five : L.card = 5)
    (pairs : pairSystem F L) (u : P) (hu : u ∈ L) (empty : r F L u = 0)
    (others : ∀ a ∈ L, a ≠ u → r F L a ≠ 0) :
    ∃ (p : Equiv.Perm P), let G := permFamily p F
      fixed ∈ G ∧ pairSystem G fixed ∧ row G fixed 4 = ∅ ∧
      (∀ i : Fin 4, (row G fixed (low i)).Nonempty) ∧ Monotone (fun i : Fin 4 => (row G fixed (low i)).card) := by
  classical
  obtain ⟨p,hL,p4,sort⟩ := orderedLabels F five u hu
  let G := permFamily p.symm F
  have back : L.map p.symm.toEmbedding = fixed := by rw [← hL]; simp [map_map]
  have gg : Space G := EFL13R6Brug.space_perm _ g
  have ll : fixed ∈ G := back ▸ mem_image.mpr ⟨L,hl,rfl⟩
  have pg : pairSystem G fixed := back ▸ perm_pairs p.symm F L pairs g hl
  have transport (a : P) :
      (row F L (p a)).image (fun B => B.map p.symm.toEmbedding) = row G fixed a := by
    simpa only [back,Equiv.symm_apply_apply,G] using map_rows p.symm F L (p a)
  have unused : row G fixed 4 = ∅ := by
    rw [← transport,p4,(row_empty g hl pairs hu).mpr empty,image_empty]
  have al (i : Fin 4) : low i ∈ fixed := mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  have pal (i : Fin 4) : p (low i) ∈ L := hL ▸ mem_map.mpr ⟨_,al i,rfl⟩
  have occupied (i : Fin 4) : (row G fixed (low i)).Nonempty := by
    rw [← transport,Finset.image_nonempty]
    apply nonempty_iff_ne_empty.mpr
    intro em
    have ne : p (low i) ≠ u := by
      rw [← p4]
      apply p.injective.ne
      intro eq
      have := congrArg (fun z : P => z.val) eq
      change i.val = 4 at this
      omega
    exact others _ (pal i) ne ((row_empty g hl pairs (pal i)).mp em)
  have ordered : Monotone (fun i : Fin 4 => (row G fixed (low i)).card) := by
    intro i j le
    simp only [← transport,card_image_of_injective _ (map_injective _)]
    exact sort le
  exact ⟨p.symm,ll,pg,unused,occupied,ordered⟩

theorem normalForm (g : Space F) (hl : L ∈ F) (five : L.card = 5)
    (pairs : pairSystem F L) (u : P) (hu : u ∈ L) (empty : r F L u = 0)
    (others : ∀ a ∈ L, a ≠ u → r F L a ≠ 0) :
    ∃ (p : Equiv.Perm P) (ms : List Nat), Admissible ms ∧
      EFLK8Packing.family ms = permFamily p F := by
  obtain ⟨p,ll,pg,unused,occupied,ordered⟩ := orderedGeometry g hl five pairs u hu empty others
  have gg := EFL13R6Brug.space_perm p g
  exact ⟨p,pack _,legal gg occupied ordered,packed_eq gg ll pg unused⟩

theorem colorable_of_codes (g : Space F) (hl : L ∈ F) (five : L.card = 5)
    (pairs : pairSystem F L) (u : P) (hu : u ∈ L) (empty : r F L u = 0)
    (others : ∀ a ∈ L, a ≠ u → r F L a ≠ 0) (limit : F.card ≤ 54)
    (catalogue : ∀ ms, Admissible ms → (EFLK8Packing.family ms).card ≤ 54 →
       EFL13Completion.Colorable (EFLK8Packing.family ms)) : EFL13Completion.Colorable F := by
  obtain ⟨p,ms,h,eq⟩ := normalForm g hl five pairs u hu empty others
  have sz : (EFLK8Packing.family ms).card ≤ 54 := by
    rw [eq,permFamily,card_image_of_injective _ (map_injective _)]
    exact limit
  exact colorable_of_permFamily p (eq ▸ catalogue ms h sz)

end EFLK8Rows

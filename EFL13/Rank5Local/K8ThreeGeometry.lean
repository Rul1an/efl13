module
public import EFL13.Rank5Local.K8Cost
@[expose] public section

namespace EFLK8Rows
open Finset LL EFL13Rank5 EFLK8Star EFL13RankSixCatalogue EFLMask Encode

/-- T1: normalisatie met alleen één ongebruikt anker u, zonder eisen aan de andere vier.
Ook het transport van rijgroottes en het beeld van `fixed` worden teruggegeven. -/
theorem orderedGeometry₀ (g : Space F) (hl : L ∈ F) (five : L.card = 5)
    (pairs : pairSystem F L) (u : P) (hu : u ∈ L) (empty : r F L u = 0) :
    ∃ q : Equiv.Perm P,
      fixed ∈ permFamily q F ∧ pairSystem (permFamily q F) fixed ∧
      row (permFamily q F) fixed 4 = ∅ ∧
      Monotone (fun i : Fin 4 => (row (permFamily q F) fixed (low i)).card) ∧
      (∀ a : P, (row (permFamily q F) fixed a).card = (row F L (q.symm a)).card) ∧
      fixed.map q.symm.toEmbedding = L := by
  classical
  obtain ⟨p,hL,p4,sort⟩ := orderedLabels F five u hu
  have back : L.map p.symm.toEmbedding = fixed := by rw [← hL]; simp [map_map]
  have ll : fixed ∈ permFamily p.symm F := back ▸ mem_image.mpr ⟨L,hl,rfl⟩
  have pg : pairSystem (permFamily p.symm F) fixed := back ▸ perm_pairs p.symm F L pairs g hl
  have transport (a : P) :
      (row F L (p a)).image (fun B => B.map p.symm.toEmbedding) =
        row (permFamily p.symm F) fixed a := by
    simpa only [back,Equiv.symm_apply_apply] using map_rows p.symm F L (p a)
  have unused : row (permFamily p.symm F) fixed 4 = ∅ := by
    rw [← transport,p4,(row_empty g hl pairs hu).mpr empty,image_empty]
  have size (a : P) : (row (permFamily p.symm F) fixed a).card = (row F L (p a)).card := by
    rw [← transport,card_image_of_injective _ (map_injective _)]
  refine ⟨p.symm,ll,pg,unused,?_,?_,?_⟩
  · intro i j le
    change (row (permFamily p.symm F) fixed (low i)).card ≤ (row (permFamily p.symm F) fixed (low j)).card
    rw [size,size]
    exact sort le
  · intro a
    rw [Equiv.symm_symm]
    exact size a
  · rw [Equiv.symm_symm]
    exact hL

/-- Een ankerrij is een matching van 2-verzamelingen in de acht buitenpunten. -/
theorem row_le_four (g : Space F) (ha : a ∈ fixed) : (row F fixed a).card ≤ 4 := by
  classical
  have dis : ((row F fixed a : Finset Line) : Set Line).PairwiseDisjoint id :=
    fun B hb C hc ne => EFLK8Rows.matching g ha (mem_coe.mp hb) (mem_coe.mp hc) ne
  have sub : (row F fixed a).biUnion id ⊆ univ \ fixed := by
    intro x hx
    obtain ⟨B,hb,xb⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp (mem_filter.mp hb).1).1 xb
  have two : ∀ B ∈ row F fixed a, (id B).card = 2 :=
    fun B hb => (mem_powersetCard.mp (mem_filter.mp hb).1).2
  have eight : (univ \ fixed).card = 8 := by decide +kernel
  have c := card_le_card sub
  rw [card_biUnion dis,sum_congr rfl two,sum_const,smul_eq_mul,eight] at c
  omega

/-- T3: drie ongebruikte ankers en m ≤ 54 geven een pack met rijen 0 en 1 leeg en rijen 2 en 3
twee kantdisjuncte perfecte matchingen van K₈. -/
theorem threeUnusedPack (g : Space F) (hl : L ∈ F) (five : L.card = 5)
    (pairs : pairSystem F L) (u : P) (hu : u ∈ L) (empty : r F L u = 0)
    (three : 3 ≤ (L.filter (fun a => r F L a = 0)).card) (limit : F.card ≤ 54) :
    ∃ (q : Equiv.Perm P) (ms : List Nat),
      EFLK8Packing.family ms = permFamily q F ∧ ms.length = 4 ∧
      (∀ i : Fin 4, ms[i.val]?.getD 0 < 2^28) ∧
      bits ms 0 = ∅ ∧ bits ms 1 = ∅ ∧ (bits ms 2).card = 4 ∧ (bits ms 3).card = 4 ∧
      (∀ a : Fin 4, ∀ i ∈ bits ms a, ∀ j ∈ bits ms a, i ≠ j → Disjoint (block i) (block j)) ∧
      Disjoint (bits ms 2) (bits ms 3) := by
  classical
  obtain ⟨q,ll,pg,unused,mono,size,image⟩ := orderedGeometry₀ g hl five pairs u hu empty
  obtain ⟨G,hG⟩ : ∃ G, G = permFamily q F := ⟨_,rfl⟩
  rw [← hG] at ll pg unused mono size
  have gg : Space G := hG ▸ EFL13R6Brug.space_perm q g
  have anchor (i : Fin 4) : low i ∈ fixed := mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  -- ongebruikte ankers transporteren
  let T := fixed.filter (fun a => (row G fixed a).card = 0)
  have sub : L.filter (fun a => r F L a = 0) ⊆ T.map q.symm.toEmbedding := by
    intro x hx
    obtain ⟨xl,rx⟩ := mem_filter.mp hx
    rw [← image] at xl
    obtain ⟨a,ha,rfl⟩ := mem_map.mp xl
    have aL : q.symm a ∈ L := by rw [← image]; exact mem_map_of_mem _ ha
    refine mem_map.mpr ⟨a,mem_filter.mpr ⟨ha,?_⟩,rfl⟩
    rw [size a,row_card g hl pairs aL]
    simpa using rx
  have T3 : 3 ≤ T.card := by
    have h := card_le_card sub
    rw [card_map] at h
    omega
  have four : (4 : P) ∈ T := mem_filter.mpr ⟨mem_insert_self _ _,by rw [unused,card_empty]⟩
  have T2 : 2 ≤ (T.erase 4).card := by rw [card_erase_of_mem four]; omega
  -- rijgroottes als variabelen (geen `let`, zodat omega ze als atomen ziet)
  obtain ⟨c,hc⟩ : ∃ c : Fin 4 → ℕ, ∀ i, c i = (row G fixed (low i)).card := ⟨_,fun _ => rfl⟩
  have cm (i j : Fin 4) (h : i ≤ j) : c i ≤ c j := by rw [hc,hc]; exact mono h
  have c1 : c 1 = 0 := by
    by_contra h1
    have h2 : c 2 ≠ 0 := by have := cm 1 2 (by decide); omega
    have h3 : c 3 ≠ 0 := by have := cm 1 3 (by decide); omega
    have only0 : T.erase 4 ⊆ {low 0} := by
      intro a ha
      obtain ⟨ne4,haT⟩ := mem_erase.mp ha
      obtain ⟨af,ca⟩ := mem_filter.mp haT
      rcases mem_insert.mp af with rfl | hi
      · exact (ne4 rfl).elim
      obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      have ci : c i = 0 := by rw [hc]; exact ca
      fin_cases i
      · exact mem_singleton.mpr rfl
      · exact (h1 ci).elim
      · exact (h2 ci).elim
      · exact (h3 ci).elim
    have h := card_le_card only0
    rw [card_singleton] at h
    omega
  have c0 : c 0 = 0 := by have := cm 0 1 (by decide); omega
  -- ten minste acht gedragen paren, en hoogstens vier per rij
  have limitG : G.card ≤ 54 := by
    rw [hG]
    simp only [permFamily,card_image_of_injective _ (map_injective _)]
    exact limit
  have card_bits (i : Fin 4) : (bits (pack G) i).card = c i := by
    rw [hc,← rowBits G i,card_image_of_injective _ blocksInj]
  have eight := at_least_eight gg ll pg unused limitG
  rw [Fin.sum_univ_four,card_bits,card_bits,card_bits,card_bits] at eight
  have le2 : c 2 ≤ 4 := by rw [hc]; exact row_le_four gg (anchor 2)
  have le3 : c 3 ≤ 4 := by rw [hc]; exact row_le_four gg (anchor 3)
  have c2 : c 2 = 4 := by omega
  have c3 : c 3 = 4 := by omega
  refine ⟨q,pack G,(packed_eq gg ll pg unused).trans hG,by simp [pack],?_,
    card_eq_zero.mp ((card_bits 0).trans c0),card_eq_zero.mp ((card_bits 1).trans c1),
    (card_bits 2).trans c2,(card_bits 3).trans c3,?_,?_⟩
  · intro i
    simpa only [pack,List.getElem?_ofFn,Fin.is_lt,↓reduceDIte,Option.getD_some] using
      mask_lt (univ.filter (fun j : Fin 28 => block j ∈ row G fixed (low i)))
  · intro a i hi j hj ne
    exact EFLK8Rows.matching gg (anchor a) (rowBits G a ▸ mem_image_of_mem block hi)
      (rowBits G a ▸ mem_image_of_mem block hj) (blocksInj.ne ne)
  · apply disjoint_left.mpr
    intro j h2 h3
    have m2 : block j ∈ row G fixed (low 2) := rowBits G 2 ▸ mem_image_of_mem block h2
    have m3 : block j ∈ row G fixed (low 3) := rowBits G 3 ▸ mem_image_of_mem block h3
    exact disjoint_left.mp (EFLK8Rows.separate gg (anchor 2) (anchor 3) (by decide)) m2 m3

/-- Lege bits en de bovengrens geven het masker 0. -/
theorem zero_of_bits (w : Nat) (h : decode 28 w = ∅) (b : w < 2^28) : w = 0 := by
  rw [← mask_decode b,h]
  decide

theorem four_list (ms : List Nat) (len : ms.length = 4) :
    ms = [ms[0]?.getD 0, ms[1]?.getD 0, ms[2]?.getD 0, ms[3]?.getD 0] := by
  match ms, len with
  | [_,_,_,_], _ => rfl

/-- De vorm die de eindige lijstcontrole nodig heeft: `[0, 0, a, b]`. -/
theorem threeUnusedShape (g : Space F) (hl : L ∈ F) (five : L.card = 5)
    (pairs : pairSystem F L) (u : P) (hu : u ∈ L) (empty : r F L u = 0)
    (three : 3 ≤ (L.filter (fun a => r F L a = 0)).card) (limit : F.card ≤ 54) :
    ∃ (q : Equiv.Perm P) (a b : Nat),
      EFLK8Packing.family [0,0,a,b] = permFamily q F ∧ a < 2^28 ∧ b < 2^28 ∧
      (decode 28 a).card = 4 ∧ (decode 28 b).card = 4 ∧ Disjoint (decode 28 a) (decode 28 b) ∧
      (∀ i ∈ decode 28 a, ∀ j ∈ decode 28 a, i ≠ j → Disjoint (block i) (block j)) ∧
      (∀ i ∈ decode 28 b, ∀ j ∈ decode 28 b, i ≠ j → Disjoint (block i) (block j)) := by
  obtain ⟨q,ms,fam,len,bnd,b0,b1,b2,b3,mat,dis⟩ :=
    threeUnusedPack g hl five pairs u hu empty three limit
  have z0 : ms[0]?.getD 0 = 0 := zero_of_bits _ b0 (bnd 0)
  have z1 : ms[1]?.getD 0 = 0 := zero_of_bits _ b1 (bnd 1)
  have shape := four_list ms len
  rw [z0,z1] at shape
  exact ⟨q,ms[2]?.getD 0,ms[3]?.getD 0,shape ▸ fam,bnd 2,bnd 3,b2,b3,dis,mat 2,mat 3⟩

end EFLK8Rows

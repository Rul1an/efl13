module
public import EFL13.PaschDec10.ExtractBlocks
public import EFL13.PaschDec10.Tetra
@[expose] public section

namespace EFLPasch
open Finset EFL13Geometry EFLMask

abbrev LocalLine := Finset (Fin 6)

/-- The local Pasch predicate from the range-five construction. -/
def ExtractPaschK7 (S : Finset LocalLine) (anc : LocalLine → Option (Fin 5)) : Prop :=
  ∃ k : Fin 5, (S.filter (fun M => M.card = 2)).card = 3 ∧
    (S.filter (fun M => M.card = 3)).card = 4 ∧
    ∀ M ∈ S, M.card = 2 → anc M = some k

theorem extractLine_inj {M N : LocalLine} {a b : Option (Fin 5)}
    (h : extractLine M a = extractLine N b) : M = N := by
  ext i
  rw [← mem_exterior_part (a := a),h,mem_exterior_part]

theorem local_linear {Q : Family} (e : Equiv.Perm (Fin 13)) (lin : Linear Q)
    (S : Finset LocalLine) (anc : LocalLine → Option (Fin 5))
    (placed : ∀ M ∈ S, (extractLine M (anc M)).map e.toEmbedding ∈ Q) :
    ∀ M ∈ S, ∀ N ∈ S, M ≠ N → (M ∩ N).card ≤ 1 := by
  intro M hm N hn ne
  have neq : (extractLine M (anc M)).map e.toEmbedding ≠
      (extractLine N (anc N)).map e.toEmbedding :=
    fun h => ne (extractLine_inj (map_injective _ h))
  have b := lin _ (placed M hm) _ (placed N hn) neq
  rw [← map_inter,card_map] at b
  have sub : (M ∩ N).map outsideEmb ⊆ extractLine M (anc M) ∩ extractLine N (anc N) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact mem_inter.mpr ⟨mem_exterior_part.mpr (mem_inter.mp hi).1,
      mem_exterior_part.mpr (mem_inter.mp hi).2⟩
  have cb := card_le_card sub
  rw [card_map] at cb
  exact cb.trans b

theorem local_distinct_anchors {Q : Family} (e : Equiv.Perm (Fin 13)) (lin : Linear Q)
    (S : Finset LocalLine) (anc : LocalLine → Option (Fin 5))
    (placed : ∀ M ∈ S, (extractLine M (anc M)).map e.toEmbedding ∈ Q)
    {M N : LocalLine} (hm : M ∈ S) (hn : N ∈ S) (ne : M ≠ N) (hit : (M ∩ N).Nonempty)
    {a : Fin 5} (am : anc M = some a) (an : anc N = some a) : False := by
  have neq : (extractLine M (anc M)).map e.toEmbedding ≠
      (extractLine N (anc N)).map e.toEmbedding :=
    fun h => ne (extractLine_inj (map_injective _ h))
  have b := lin _ (placed M hm) _ (placed N hn) neq
  rw [← map_inter,card_map] at b
  obtain ⟨i,hi⟩ := hit
  have sub : ({anchorPoint a,outsidePoint i} : Line) ⊆
      extractLine M (anc M) ∩ extractLine N (anc N) := by
    refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
    · simp [am,an,extractLine]
    · exact mem_inter.mpr ⟨mem_exterior_part.mpr (mem_inter.mp hi).1,
        mem_exterior_part.mpr (mem_inter.mp hi).2⟩
  have c := card_le_card sub
  rw [card_pair (anchor_ne_outside a i)] at c
  omega

end EFLPasch

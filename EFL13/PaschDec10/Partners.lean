module
public import EFL13.PaschDec10.Tetra
@[expose] public section

namespace EFLPasch
open Finset
def stdPair : Fin 3 → Tri
  | 0 => {2,3}
  | 1 => {1,4}
  | 2 => {0,5}

/-- Only the three opposite pairs are compatible with all four Pasch triples. -/
private theorem classify_pair : ∀ L : Tri, L.card = 2 →
    (∀ i, (L ∩ stdTriple i).card ≤ 1) → ∃ j, stdPair j = L := by decide +kernel

theorem partners_of_tetrahedron (S : Finset Tri) (σ : Equiv.Perm (Fin 6))
    (linear : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1)
    (pairs : (S.filter (·.card = 2)).card = 3)
    (triples : ∀ i, (stdTriple i).map σ.toEmbedding ∈ S) :
    ∀ j, (stdPair j).map σ.toEmbedding ∈ S := by
  let B := S.filter (·.card = 2)
  let K := (univ : Finset (Fin 3)).image (fun j => (stdPair j).map σ.toEmbedding)
  have sub : B ⊆ K := by
    intro L h
    obtain ⟨hl,sz⟩ := mem_filter.mp h
    let V := L.map σ.symm.toEmbedding
    have back : V.map σ.toEmbedding = L := by ext x; simp [V]
    have vsize : V.card = 2 := by simpa [V] using sz
    have compatible (i : Fin 4) : (V ∩ stdTriple i).card ≤ 1 := by
      have three : ∀ i, (stdTriple i).card = 3 := by decide
      have ne : L ≠ (stdTriple i).map σ.toEmbedding := by
        intro e
        have hh := congrArg Finset.card e
        rw [sz,card_map,three] at hh
        contradiction
      have h := linear L hl _ (triples i) ne
      rwa [← back,← map_inter,card_map] at h
    obtain ⟨j,hj⟩ := classify_pair V vsize compatible
    exact mem_image.mpr ⟨j,mem_univ _,hj ▸ back⟩
  have eq : B = K := eq_of_subset_of_card_le sub (by
    calc K.card ≤ (univ : Finset (Fin 3)).card := card_image_le
         _ = B.card := by simpa [B] using pairs.symm)
  intro j
  have hj : (stdPair j).map σ.toEmbedding ∈ K := mem_image_of_mem _ (mem_univ j)
  exact (mem_filter.mp (eq ▸ hj)).1

end EFLPasch

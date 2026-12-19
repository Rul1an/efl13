module
public import EFL13.M33Three.SevenLink
@[expose] public section
namespace EFL13M33Three.Seven
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Outside.Regular Finset
structure OutsideSet (a : Fin 13) (E : Family) : Prop where
  lin : Linear E
  triple : ∀ L ∈ E, L.card = 3
  away : ∀ L ∈ E, a ∉ L
  cap : ∀ x, (E.filter (x ∈ ·)).card ≤ 2

def Normal (n : Nat) (layer : Layer) :=
  ∀ (a : Fin 13) (E : Family), OutsideSet a E → E.card = n →
    ∃ s ∈ layer, ∃ σ : Equiv.Perm (Fin 13), σ a = 12 ∧ permFamily σ E = decoded s

theorem start : Normal 0 [[]] := by
  intro a E _ size
  refine ⟨[],by simp,Equiv.swap a 12,by simp,?_⟩
  simp [permFamily,card_eq_zero.mp size,decoded]

theorem grow {n : Nat} {layer next : Layer} (old : Normal n layer)
    (all : ∀ s ∈ layer, Step s next) : Normal (n+1) next := by
  intro a E ok size
  obtain ⟨L,hl⟩ := card_pos.mp (show 0 < E.card by omega)
  have sub := erase_subset L E
  have sm : OutsideSet a (E.erase L) :=
    ⟨fun X hx Y hy => ok.lin X (sub hx) Y (sub hy),fun X h => ok.triple _ (sub h),
      fun X h => ok.away _ (sub h),fun p => (card_le_card (filter_subset_filter _ sub)).trans (ok.cap p)⟩
  obtain ⟨s,hs,σ,sa,eq⟩ := old a _ sm (by rw [card_erase_of_mem hl,size];omega)
  let M := L.map σ.toEmbedding
  have allow : allowed (decoded s) M := by
    rw [← eq]
    refine ⟨by simpa [M] using ok.triple _ hl,?_,?_,?_⟩
    · intro h
      rw [← sa] at h
      exact ok.away L hl ((mem_map' σ.toEmbedding).mp h)
    · intro U hu
      obtain ⟨T,ht,rfl⟩ := mem_image.mp hu
      change (L.map σ.toEmbedding ∩ T.map σ.toEmbedding).card ≤ 1
      rw [← map_inter,card_map]
      exact ok.lin L hl _ (sub ht) (mem_erase.mp ht).1.symm
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hx
    have inc : (permFamily σ (E.erase L)).filter (σ.toEmbedding p ∈ ·) ⊆
        permFamily σ ((E.filter (p ∈ ·)).erase L) := by
      intro N hn
      obtain ⟨mem,hit⟩ := mem_filter.mp hn
      obtain ⟨T,ht,rfl⟩ := mem_image.mp mem
      exact mem_image.mpr ⟨T,mem_erase.mpr ⟨(mem_erase.mp ht).1,
        mem_filter.mpr ⟨sub ht,(mem_map' σ.toEmbedding).mp hit⟩⟩,rfl⟩
    apply (card_le_card inc).trans
    apply card_image_le.trans
    have cap := ok.cap p
    rw [card_erase_of_mem (mem_filter.mpr ⟨hl,hp⟩)]
    omega
  obtain ⟨z,hz,τ,fix,move⟩ := all s hs M allow
  refine ⟨z,hz,σ.trans τ,by simp [sa,fix],?_⟩
  have more : permFamily σ E = insert M (decoded s) := by
    rw [← eq]
    conv => lhs; rw [← insert_erase hl]
    exact image_insert _ _ _
  rw [TenTwo.trans_family,more,move]
end EFL13M33Three.Seven

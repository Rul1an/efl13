module
public import EFL13.M33Three.QuadNineCliqueMap
public import EFL13.M33Three.QuadNineCliqueFree
public import EFL13.M33Three.QuadNineCliqueSubset
public import EFL13.M33Three.QuadNineCliquePaint
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Family} {L : Line}
namespace Clique
def model (R : Fin 4 → Family) : Family :=
  insert ({9,10,11,12} : Line)
    (univ.biUnion (fun i => (R i).image (fun e => insert (top i) e)))

theorem decompose (T : Order4 F L) (S : Quad F L) {M : Line} (m : M ∈ Anc F L)
    (i : Fin 4) (hx : (T.anchor i).val ∈ M) :
    M = insert (T.anchor i).val (M \ L) := by
  have step : M ∩ L = {(T.anchor i).val} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx,(T.anchor i).property⟩))
      (by rw [(S.anc m).2.1,card_singleton])).symm
  ext x
  constructor
  · intro mx
    by_cases lx : x ∈ L
    · have h : x ∈ M ∩ L := mem_inter.mpr ⟨mx,lx⟩
      rw [step] at h
      exact mem_insert.mpr (.inl (mem_singleton.mp h))
    exact mem_insert.mpr (.inr (mem_sdiff.mpr ⟨mx,lx⟩))
  · intro h
    rcases mem_insert.mp h with rfl|a
    · exact hx
    exact (mem_sdiff.mp a).1

theorem translate (T : Order4 F L) (S : Quad F L)
    (τ : Point ↪ Point) (R : Fin 4 → Family) (ρ : Fin 4 → Fin 4)
    (sur : Function.Surjective ρ) (hl : L.map τ = ({9,10,11,12} : Line))
    (lab : ∀ i, τ (T.anchor i).val = top (ρ i))
    (eq : ∀ i, send τ (T.R i) = R (ρ i)) :
    send τ (cliqueCore F L) = model R := by
  unfold send cliqueCore model
  rw [image_insert,hl]
  congr 1
  ext D
  constructor
  · intro h
    obtain ⟨M,m,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (M ∩ L).card by rw [(S.anc m).2.1];decide)
    obtain ⟨mx,lx⟩ := mem_inter.mp hx
    let i := T.index x
    have xi : (T.anchor i).val = x := T.back x lx
    have ax : (T.anchor i).val ∈ M := xi.symm ▸ mx
    have inrow : M \ L ∈ T.R i := mem_image.mpr ⟨M,mem_thru.mpr ⟨m,ax⟩,rfl⟩
    refine mem_biUnion.mpr ⟨ρ i,mem_univ _,?_⟩
    rw [← eq i]
    exact mem_image.mpr ⟨_,mem_image_of_mem (fun e : Line => e.map τ) inrow,
      by rw [← lab i,← map_insert,← decompose T S m i ax]⟩
  · intro h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    obtain ⟨i,rfl⟩ := sur j
    rw [← eq i] at hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    obtain ⟨M,m,rfl⟩ := mem_image.mp hf
    obtain ⟨m',ax⟩ := mem_thru.mp m
    exact mem_image.mpr ⟨M,m',by rw [← lab i,← map_insert,← decompose T S m' i ax]⟩

theorem close (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (τ : Point ↪ Point) (R : Fin 4 → Family) (ρ : Fin 4 → Fin 4)
    (sur : Function.Surjective ρ) (hl : L.map τ = ({9,10,11,12} : Line))
    (lab : ∀ i, τ (T.anchor i).val = top (ρ i))
    (eq : ∀ i, send τ (T.R i) = R (ρ i))
    (ok : Paintable 12 (completion (model R))) : Colorable F := by
  obtain ⟨c,hc⟩ := ok
  exact cliqueFree dis τ _ c hc (cliqueSubsetCompletion S τ _ (translate T S τ R ρ sur hl lab eq))

end Clique
end EFL13M33Three.QuadNine

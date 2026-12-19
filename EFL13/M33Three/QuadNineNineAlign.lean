module
public import EFL13.M33Three.QuadNineNineBank
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Family} {L : Line}
namespace NineRows
theorem reindex {R U : Fin 4 → Family} (ρ : Equiv.Perm (Fin 4))
    (align : ∀ i, R i = U (ρ i)) (h : SpaceFor firstNine U) : SpaceFor firstNine R := by
  obtain ⟨p,u,inj,rain,hall,avail⟩ := h
  refine ⟨p,u,inj,fun i => by rw [align i];exact rain _,?_,?_⟩
  · intro V
    have le := hall (V.map ρ.toEmbedding)
    rw [sum_map] at le
    have eq : ∑ i ∈ V, Requests R i = ∑ i ∈ V, Requests U (ρ.toEmbedding i) := by
      apply sum_congr rfl
      intro i _
      rw [Requests,align i,Requests]
      rfl
    rw [eq]
    apply le.trans
    apply card_le_card
    intro x h
    obtain ⟨j,hj,m⟩ := mem_biUnion.mp h
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    exact mem_biUnion.mpr ⟨i,hi,by rw [align i];exact m⟩
  intro x hx miss
  obtain ⟨j,m⟩ := avail x hx (by
    intro j
    obtain ⟨i,rfl⟩ := ρ.surjective j
    rw [← align i]
    exact miss _)
  obtain ⟨i,rfl⟩ := ρ.surjective j
  exact ⟨i,by rw [align i];exact m⟩

theorem aligned (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (σ : Point ↪ Point) (out : (outside L).map σ = firstNine)
    (ρ : Equiv.Perm (Fin 4)) (U : Fin 4 → Family)
    (align : ∀ i, send σ (T.R i) = U (ρ i)) (h : Win U) : Colorable F := by
  rcases h with left|right
  · apply useSpace T S dis
    apply pull _ σ
    rw [out]
    exact reindex ρ align left
  obtain ⟨τ,ext,lab,hl⟩ := cliqueJoin T σ out ρ ρ.injective
  apply Clique.close T S dis τ U ρ ρ.surjective hl lab _ right
  intro i
  rw [← align i]
  apply image_congr
  intro e he
  change e.map τ = e.map σ
  rw [map_eq_image,map_eq_image]
  exact image_congr (fun _ hx => ext _ ((T.edge S i).inside e he hx))
end NineRows
end EFL13M33Three.QuadNine

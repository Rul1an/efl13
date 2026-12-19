module
public import EFL13.M33Three.QuadNineMove
public import EFL13.M33Three.QuadNinePatch
@[expose] public section

namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem cliqueShortImage {Y : Line} {A : Family} (a : Row Y A) (sa : A.card = 2)
    (σ : Point ↪ Point) (h : (support A).map σ = ({0,1,2,3} : Line)) :
    send σ A = {{0,1},{2,3}} ∨ send σ A = {{0,2},{1,3}} ∨ send σ A = {{0,3},{1,2}} := by
  let V : Line := {0,1,2,3}
  let pairs := V.powersetCard 2
  let rows := (pairs.powersetCard 2).filter (fun B => (support B).card = 4)
  have exactRows : rows =
      ({{{0,1},{2,3}},{{0,2},{1,3}},{{0,3},{1,2}}} : Finset Family) := by
    unfold rows pairs V
    decide +kernel
  have hits : send σ A ∈ rows := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,(send_size σ A).trans sa⟩,?_⟩
    · intro e he
      obtain ⟨f,hf,rfl⟩ := mem_image.mp he
      refine mem_powersetCard.mpr ⟨?_,by rw [card_map,a.size f hf]⟩
      change f.map σ ⊆ ({0,1,2,3} : Line)
      rw [← h]
      exact map_subset_map.mpr (fun x hx => mem_biUnion.mpr ⟨f,hf,hx⟩)
    · rw [(a.sendTo σ).card,send_size,sa]
  rw [exactRows] at hits
  simpa only [mem_insert,mem_singleton] using hits

end EFL13M33Three.QuadNine

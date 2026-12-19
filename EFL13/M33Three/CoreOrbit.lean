module
public import EFL13.M22.Kernel
@[expose] public section

namespace EFL13M33Three
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue Finset

/-- All completions of a fixed core containing every line of size at least four. -/
def CoreSol (S : Family) : Prop := ∀ Q : Family, Linear Q → (∀ L ∈ Q, 2 ≤ L.card) →
    S ⊆ Q → (∀ L ∈ Q, 4 ≤ L.card → L ∈ S) → Colorable Q

theorem core_orbit (e : Equiv.Perm (Fin 13)) {S T : Family} (eq : permFamily e S = T)
    (ht : CoreSol T) : CoreSol S := by
  intro Q lin size req big
  apply colorable_of_permFamily e
  apply ht
  · intro A ha B hb ne
    obtain ⟨L,hL,rfl⟩ := mem_image.mp ha
    obtain ⟨M,hM,rfl⟩ := mem_image.mp hb
    simpa only [← map_inter,card_map] using lin L hL M hM (fun h => ne (h ▸ rfl))
  · intro A ha
    obtain ⟨L,hL,rfl⟩ := mem_image.mp ha
    simpa only [card_map] using size L hL
  · rw [← eq]
    exact image_mono _ req
  · intro A ha large
    obtain ⟨L,hL,rfl⟩ := mem_image.mp ha
    rw [← eq]
    exact mem_image_of_mem _ (big _ hL (by simpa only [card_map] using large))

end EFL13M33Three

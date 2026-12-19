module
public import EFL13.M33Three.NineMove
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset
open EFL13RankSixCatalogue EFL13M33Stars Seven
def AtLayer (a b c : Fin 13) (F : Family) (layer : Layer) :=
  ∃ s ∈ layer, ∃ σ : Equiv.Perm (Fin 13), Fix σ a b c ∧ permFamily σ F = decoded s

def NF (m n : Nat) (layer : Layer) :=
  ∀ (a b c : Fin 13), (∃ σ, Fix σ a b c) →
    ∀ F G : Family, F.card = m → G.card = n →
      (∀ L ∈ F, Kind false a b c L) → (∀ L ∈ G, Kind true a b c L) →
      Linear (F ∪ G) → AtLayer a b c (F ∪ G) layer

theorem initial : NF 0 0 [[]] := by
  intro a b c pin F G f g _ _ _
  obtain ⟨σ,eq⟩ := pin
  exact ⟨[],by simp,σ,eq,by simp [card_eq_zero.mp f,card_eq_zero.mp g,permFamily,decoded]⟩

theorem push {a b c : Fin 13} {F : Family} {L : Line} {k : Bool} {layer next : Layer}
    (prev : AtLayer a b c F layer) (h : Kind k a b c L) (absent : L ∉ F)
    (lin : Linear (insert L F)) (steps : ∀ s ∈ layer, Step9 k s next) :
    AtLayer a b c (insert L F) next := by
  obtain ⟨s,hs,σ,⟨sa,sb,sc⟩,eq⟩ := prev
  let M := L.map σ.toEmbedding
  have typ : Kind k 10 11 12 M := by
    rw [← sa,← sb,← sc]
    exact ⟨by simpa [M] using h.1,fun v => h.2.1 ((mem_map' σ.toEmbedding).mp v),
      fun v => h.2.2.1 ((mem_map' σ.toEmbedding).mp v),(mem_map' σ.toEmbedding).trans h.2.2.2⟩
  have sep (N) (hn : N ∈ decoded s) : (M ∩ N).card ≤ 1 := by
    rw [← eq] at hn
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hn
    change (L.map σ.toEmbedding ∩ U.map σ.toEmbedding).card ≤ 1
    rw [← map_inter,card_map]
    exact lin _ (mem_insert_self _ _) _ (mem_insert_of_mem hu) (fun v => absent (v ▸ hu))
  obtain ⟨z,hz,τ,⟨ta,tb,tc⟩,move⟩ := steps s hs M typ sep
  refine ⟨z,hz,σ.trans τ,⟨by simp [sa,ta],by simp [sb,tb],by simp [sc,tc]⟩,?_⟩
  have update : permFamily σ (insert L F) = insert M (decoded s) := by
    rw [← eq]
    exact image_insert _ _ _
  rw [TenTwo.trans_family,update,move]

theorem growOut {m : Nat} {layer next : Layer} (old : NF m 0 layer)
    (steps : ∀ s ∈ layer, Step9 false s next) : NF (m+1) 0 next := by
  intro a b c pin F G f g out star lin
  obtain ⟨L,hl⟩ := card_pos.mp (show 0 < F.card by omega)
  have incl := union_subset_union (erase_subset L F) (Subset.refl G)
  have prev := old a b c pin (F.erase L) G (by rw [card_erase_of_mem hl,f];omega) g
    (fun X hx => out X (mem_of_mem_erase hx)) star (fun X x Y y => lin X (incl x) Y (incl y))
  have eq : insert L (F.erase L ∪ G) = F ∪ G := by rw [← insert_union,insert_erase hl]
  rw [← eq]
  apply push prev (out L hl) _ (by rwa [eq]) steps
  simp [card_eq_zero.mp g]

theorem growFan {m n : Nat} {layer next : Layer} (old : NF m n layer)
    (steps : ∀ s ∈ layer, Step9 true s next) : NF m (n+1) next := by
  intro a b c pin F G f g out star lin
  obtain ⟨L,hl⟩ := card_pos.mp (show 0 < G.card by omega)
  have incl := union_subset_union (Subset.refl F) (erase_subset L G)
  have prev := old a b c pin F (G.erase L) f (by rw [card_erase_of_mem hl,g];omega)
    out (fun X hx => star X (mem_of_mem_erase hx)) (fun X x Y y => lin X (incl x) Y (incl y))
  have eq : insert L (F ∪ G.erase L) = F ∪ G := by rw [union_comm F,← insert_union,insert_erase hl,union_comm]
  rw [← eq]
  apply push prev (star L hl) _ (by rwa [eq]) steps
  intro h
  have l := (mem_union.mp h).resolve_right (notMem_erase _ _)
  have bad := (out L l).2.2.2.mp ((star L hl).2.2.2.mpr rfl)
  contradiction
end EFL13M33Three.NineSplit

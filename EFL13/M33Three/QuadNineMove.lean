module
public import EFL13.M33Three.QuadNineNormal
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 2600000
def send (σ : P ↪ P) (A : Family) := A.image (fun e => e.map σ)
variable {Y e f : Line} {A B : Family} {σ : P ↪ P} {p : Lab} {u : Shade}

theorem send_size (σ : P ↪ P) (A : Family) : (send σ A).card = A.card :=
  card_image_of_injective _ (map_injective σ)
theorem send_apart (σ : P ↪ P) (d : Disjoint A B) : Disjoint (send σ A) (send σ B) := by
  apply disjoint_left.mpr
  intro x a b
  obtain ⟨e,he,rfl⟩ := mem_image.mp a
  obtain ⟨f,hf,eq⟩ := mem_image.mp b
  exact disjoint_left.mp d he (map_injective σ eq ▸ hf)
theorem Row.sendTo (a : Row Y A) (σ : P ↪ P) : Row (Y.map σ) (send σ A) := by
  constructor
  · intro m h
    obtain ⟨e,i,rfl⟩ := mem_image.mp h
    exact map_subset_map.mpr (a.inside _ i)
  · intro m h
    obtain ⟨e,i,rfl⟩ := mem_image.mp h
    rw [card_map,a.size _ i]
  · intro m h n k ne
    obtain ⟨e,i,rfl⟩ := mem_image.mp h
    obtain ⟨f,j,rfl⟩ := mem_image.mp k
    apply disjoint_left.mpr
    intro x h g
    obtain ⟨y,hy,rfl⟩ := mem_map.mp h
    exact disjoint_left.mp (a.apart e i f j (fun eq => ne (eq ▸ rfl))) hy ((mem_map' σ).mp g)

theorem middle_send (p : Lab) (σ : P ↪ P) (e : Line) :
    middle p (e.map σ) = middle (p ∘ σ) e := by
  simp [middle,sum_map]

theorem Rainbow.pull (h : Rainbow p u (send σ A)) : Rainbow (p ∘ σ) u A := by
  constructor
  · intro e he f hf eq
    apply map_injective σ
    exact h.separate (mem_image_of_mem _ he) (mem_image_of_mem _ hf)
      (by rw [middle_send,middle_send];exact eq)
  · intro e he
    rw [← middle_send]
    exact h.spare _ (mem_image_of_mem _ he)

theorem taken_send (p : Lab) (σ : P ↪ P) (A : Family) (u : Shade) :
    taken p u (send σ A) = taken (p ∘ σ) u A := by
  unfold taken send
  rw [image_image]
  simp only [Function.comp_def,middle_send]

theorem support_send (σ : P ↪ P) (A : Family) (x : P) :
    σ x ∈ support (send σ A) ↔ x ∈ support A := by
  constructor
  · intro m
    obtain ⟨e,h,i⟩ := mem_biUnion.mp m
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨f,hf,(mem_map' σ).mp i⟩
  · intro m
    obtain ⟨e,h,i⟩ := mem_biUnion.mp m
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem (fun f => f.map σ) h,mem_map_of_mem σ i⟩

theorem free_send (p : Lab) (σ : P ↪ P) (A : Family) (Y : Line) (u : Shade) :
    free (Y.map σ) p u (send σ A) = (free Y (p ∘ σ) u A).map σ := by
  ext z
  constructor
  · intro m
    obtain ⟨k,w⟩ := mem_filter.mp m
    obtain ⟨a,b⟩ := mem_sdiff.mp k
    obtain ⟨x,hx,rfl⟩ := mem_map.mp a
    rw [taken_send] at w
    exact mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,fun v => b ((support_send σ A x).mpr v)⟩,w⟩,rfl⟩
  · intro m
    obtain ⟨x,hx,rfl⟩ := mem_map.mp m
    obtain ⟨k,w⟩ := mem_filter.mp hx
    obtain ⟨a,b⟩ := mem_sdiff.mp k
    rw [free,taken_send]
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_map_of_mem σ a,fun v => b ((support_send σ A x).mp v)⟩,w⟩
end EFL13M33Three.QuadNine

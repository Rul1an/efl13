module
public import EFL13.M33Three.ReciprocalBank54
public import EFL13.M33Three.ReciprocalStage7
public import EFL13.M33Three.ReciprocalTransfer
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open Outside (Rain60 Bank54 remaining54 eighteen54 Small54)
open EFL13Geometry EFL13Completion
set_option maxHeartbeats 3200000
open Finset EFLOuter
theorem reduceBank54
    (input : ∀ a b c s : ℕ, (a+1,b+1,c+1,s) ∈ remaining54 →
      ∃ source, Stage s source ∧ Panel source a b c) : Bank54 := by
  intro Y D A B C ten lin tri ra rb rc sa sb sc ab ac bc shape
  obtain ⟨source,stage,panel⟩ := input _ _ _ _ shape
  obtain ⟨r,m,σ,y,rep⟩ := stage Y D ten lin tri rfl
  have ls : Stripe3.Listed (send σ D) r := by
    unfold Stripe3.Listed send
    rw [image_image]
    exact rep
  have triples (M) (i : M ∈ send σ D) : M.card = 3 := by
    obtain ⟨N,n,rfl⟩ := mem_image.mp i
    rw [card_map,(tri _ n).2]
  have sub {X : Family} (v : X ⊆ net Y D) : send σ X ⊆ net (Y.map σ) (send σ D) := by
    intro N n
    obtain ⟨M,h,rfl⟩ := mem_image.mp n
    exact inNet_send σ (v h)
  have f := panel r m
  unfold Entry at f
  rw [← y] at f
  obtain ⟨g,w,x,z,u⟩ := f _ _ _ _ ls triples (ra.sendTo σ) (rb.sendTo σ) (rc.sendTo σ)
    (sub sa) (sub sb) (sub sc) (send_apart σ ab) (send_apart σ ac) (send_apart σ bc)
    (send_size σ A) (send_size σ B) (send_size σ C)
  exact ⟨_,pullWorks w,pullRain x,pullRain z,pullRain u⟩
structure NinePanels : Prop where
  p433 : Panel lev7 4 3 3
  p533 : Panel lev6 5 3 3
  p443 : Panel lev6 4 4 3
  p543 : Panel lev5 5 4 3
  p553 : Panel lev4 5 5 3
  p444 : Panel lev5 4 4 4
  p544 : Panel lev4 5 4 4
  p554 : Panel lev3 5 5 4
  p555 : Panel lev2 5 5 5

theorem nine54 (p : NinePanels) : Bank54 := by
  apply reduceBank54
  intro a b c s h
  simp only [remaining54,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h|h|h
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 4 := by omega
    obtain rfl : b = 3 := by omega
    obtain rfl : c = 3 := by omega
    exact ⟨_,stage7,p.p433⟩
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 5 := by omega
    obtain rfl : b = 3 := by omega
    obtain rfl : c = 3 := by omega
    exact ⟨_,stage6,p.p533⟩
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 4 := by omega
    obtain rfl : b = 4 := by omega
    obtain rfl : c = 3 := by omega
    exact ⟨_,stage6,p.p443⟩
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 5 := by omega
    obtain rfl : b = 4 := by omega
    obtain rfl : c = 3 := by omega
    exact ⟨_,stage5,p.p543⟩
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 5 := by omega
    obtain rfl : b = 5 := by omega
    obtain rfl : c = 3 := by omega
    exact ⟨_,stage4,p.p553⟩
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 4 := by omega
    obtain rfl : b = 4 := by omega
    obtain rfl : c = 4 := by omega
    exact ⟨_,stage5,p.p444⟩
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 5 := by omega
    obtain rfl : b = 4 := by omega
    obtain rfl : c = 4 := by omega
    exact ⟨_,stage4,p.p544⟩
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 5 := by omega
    obtain rfl : b = 5 := by omega
    obtain rfl : c = 4 := by omega
    exact ⟨_,stage3,p.p554⟩
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 5 := by omega
    obtain rfl : b = 5 := by omega
    obtain rfl : c = 5 := by omega
    exact ⟨_,stage2,p.p555⟩

theorem fromNine54 {Q : Family} (p : NinePanels) (small : Small54) (lin : Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 18) :
    Colorable Q := eighteen54 (nine54 p) small lin sz cap t
end EFL13M33Three.QuadNine.Walk10

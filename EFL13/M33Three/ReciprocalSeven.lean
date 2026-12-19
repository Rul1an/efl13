module
public import EFL13.M33Three.ReciprocalBankSeven
public import EFL13.M33Three.ReciprocalStage7
public import EFL13.M33Three.ReciprocalTransfer
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open Outside (Rain60 BankSeven remainingSeven nineteenSeven)
open EFL13Geometry EFL13Completion
set_option maxHeartbeats 3200000
open Finset EFLOuter
theorem reduceBankSeven
    (input : ∀ a b c s : ℕ, (a+1,b+1,c+1,s) ∈ remainingSeven →
      ∃ source, Stage s source ∧ Panel source a b c) : BankSeven := by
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
structure SevenPanels : Prop where
  p533 : Panel lev7 5 3 3
  p443 : Panel lev7 4 4 3
  p543 : Panel lev6 5 4 3
  p553 : Panel lev5 5 5 3
  p444 : Panel lev6 4 4 4
  p544 : Panel lev5 5 4 4
  p554 : Panel lev4 5 5 4

theorem seven (p : SevenPanels) : BankSeven := by
  apply reduceBankSeven
  intro a b c s h
  simp only [remainingSeven,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 5 := by omega
    obtain rfl : b = 3 := by omega
    obtain rfl : c = 3 := by omega
    exact ⟨_,stage7,p.p533⟩
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 4 := by omega
    obtain rfl : b = 4 := by omega
    obtain rfl : c = 3 := by omega
    exact ⟨_,stage7,p.p443⟩
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 5 := by omega
    obtain rfl : b = 4 := by omega
    obtain rfl : c = 3 := by omega
    exact ⟨_,stage6,p.p543⟩
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 5 := by omega
    obtain rfl : b = 5 := by omega
    obtain rfl : c = 3 := by omega
    exact ⟨_,stage5,p.p553⟩
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 4 := by omega
    obtain rfl : b = 4 := by omega
    obtain rfl : c = 4 := by omega
    exact ⟨_,stage6,p.p444⟩
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 5 := by omega
    obtain rfl : b = 4 := by omega
    obtain rfl : c = 4 := by omega
    exact ⟨_,stage5,p.p544⟩
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 5 := by omega
    obtain rfl : b = 5 := by omega
    obtain rfl : c = 4 := by omega
    exact ⟨_,stage4,p.p554⟩

theorem fromSeven {Q : Family} (p : SevenPanels) (lin : Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 19) :
    Colorable Q := nineteenSeven (seven p) lin sz cap t
end EFL13M33Three.QuadNine.Walk10

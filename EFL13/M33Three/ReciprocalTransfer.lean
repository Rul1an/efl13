module
public import EFL13.M33Three.ReciprocalPaint
public import EFL13.M33Three.QuadNineRoute3
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open Finset EFLOuter
open EFL13Geometry (Family Linear)
open Outside (Rain60 Bank60 remaining60)
set_option maxHeartbeats 3200000
def Entry (roots : Rep) (a b c : ℕ) :=
  ∀ (T A B C : Family), Stripe3.Listed T roots → (∀ M ∈ T, M.card = 3) →
  Row firstTen A → Row firstTen B → Row firstTen C →
  A ⊆ net firstTen T → B ⊆ net firstTen T → C ⊆ net firstTen T →
  Disjoint A B → Disjoint A C → Disjoint B C →
  A.card = a → B.card = b → C.card = c →
  ∃ g, Works firstTen T g ∧ Rain60 g A ∧ Rain60 g B ∧ Rain60 g C

def Panel (source : Layer) (a b c : ℕ) := ∀ r ∈ source, Entry r a b c
theorem pullRain {g : Line → Shade} {σ : P ↪ P} {A : Family}
    (h : Rain60 g (send σ A)) : Rain60 (fun M => g (M.map σ)) A := by
  intro M m N n e
  exact map_injective σ (h (mem_image_of_mem (fun z : Line => z.map σ) m)
    (mem_image_of_mem (fun z : Line => z.map σ) n) e)

theorem reduceBank
    (input : ∀ a b c s : ℕ, (a+1,b+1,c+1,s) ∈ remaining60 →
      ∃ source, Stage s source ∧ Panel source a b c) : Bank60 := by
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
end EFL13M33Three.QuadNine.Walk10

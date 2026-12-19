module
public import EFL13.M33Three.QuadNineMarkClose
public import EFL13.M33Three.QuadNineStage6Y
@[expose] public section
namespace EFL13M33Three.QuadNine
open Cells Finset LL EFL13Completion Walk8
open EFL13Geometry (Family count)
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 3200000
variable {F : Family} {L : Line}
def SixMass := ∀ t ∈ lev6, Bank8 7 t
def AtSeven := ∀ {Q : Family} {A : Line}, Quad Q A → (outer Q A).card = 7 → Colorable Q

theorem Quad.sixAtEighteen (S : Quad F L) (total : count F 3 = 18)
    (n : (outer F L).card = 6) (bank : SixMass) : Colorable F := by
  obtain ⟨t,g,σ,y,lab⟩ := stage6 S _ (Subset.rfl : outer F L ⊆ outer F L) n
  have ls : Stripe3.Listed (send σ (outer F L)) t := by
    simpa only [Stripe3.Listed,reprOf,send,image_image,Function.comp_def] using lab
  have := S.tally
  exact S.viaMass (by decide : 7 ≤ 8) (by omega) y ls (bank t g)

theorem Quad.eighteenVia (S : Quad F L) (total : count F 3 = 18)
    (five : CoversRemaining) (six : SixMass) (seven : AtSeven) : Colorable F :=
  S.reduce37 total five (fun n => S.sixAtEighteen total n six) (seven S)

end EFL13M33Three.QuadNine

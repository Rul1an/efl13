module
public import EFL13.M33Three.ReciprocalTwoBatchGrowSix
public import EFL13.M33Three.ReciprocalTwoBatchSevenShapes
public import EFL13.M33Three.ReciprocalTwoBatchOddGap
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion Walk8 Mono39
open EFL13Geometry (Family)
open EFLOuter (mask mask_injective)
set_option maxHeartbeats 4200000

theorem fromSevenWide {layer : Layer} {extra : Extra7} {d low : ℕ}
    (small : ∀ t ∈ layer, t.toFinset.card ≤ 6)
    (pal : SevenPalette layer extra) (cells : Supply7 layer extra low)
    (lo : low ≤ d) (hi : d ≤ 7) : DirectBank d layer := by
  intro t ht T ls tri R h _ total
  have s : T.card ≤ 6 := by
    have eq : T.image mask = t.toFinset := ls
    rw [← card_image_of_injective T mask_injective, eq]
    exact small _ ht
  have at7 : PaletteAt T 7 (extra T) := fun U v a m => pal _ ht _ ls tri U v (seven v a m)
  obtain ⟨c,u,w,e,f⟩ := at7.uptoEight tri (by decide) s h (by omega)
  exact cells _ ht _ ls tri _ h (by omega) (by omega) c u w e f


theorem atFiveSeven {extra : Extra7} (pal : SevenPalette lev5 extra)
    (cells : Supply7 lev5 extra 3) {t : ℕ} (lo : 8 ≤ t) (hi : t ≤ 12) :
    AtCross t 5 := by
  intro F L S total n _
  exact S.viaDirect total n (stage5 S)
    (fromSevenWide (by decide +kernel) pal cells (by omega) (by omega))

theorem atSixSeven {extra : Extra7} (pal : SevenPalette lev6 extra)
    (cells : Supply7 lev6 extra 2) {t : ℕ} (lo : 8 ≤ t) (hi : t ≤ 13) :
    AtCross t 6 := by
  intro F L S total n _
  exact S.viaDirect total n (stage6 S)
    (fromSevenWide (by decide +kernel) pal cells (by omega) (by omega))
end EFL13M33Three.QuadNine

module
public import EFL13.M33Three.QuadNineNineAlign
public import EFL13.M33Three.QuadNineNineRest
public import EFL13.M33Three.QuadNineNineBook
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Family} {L : Line}
namespace NineRows
def Reaches (T : Order4 F L) :=
  ∃ (σ : Point ↪ Point) (ρ : Equiv.Perm (Fin 4)) (U : Fin 4 → Family),
    (outside L).map σ = firstNine ∧ (∀ i, send σ (T.R i) = U (ρ i)) ∧
    (SpaceFor firstNine U ∨ ∃ q ∈ book, U = named q)

theorem discharge (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (plan : Reaches T) : Colorable F := by
  obtain ⟨σ,ρ,U,out,align,step⟩ := plan
  apply aligned T S dis σ out ρ U align
  rcases step with left|⟨q,h,rfl⟩
  · exact .inl left
  exact .inr (found h)

def ShortCover :=
  ∀ {Q : Family} {K : Line} (T : Order4 Q K), Quad Q K →
    (T.form = (4,2,2,1) ∨ Open3222 T) → Reaches T

theorem viaShort (cover : ShortCover)
    {Q : Family} (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 9 + (outer Q L).card ≤ count Q 3) (dis : Separated Q L) : Colorable Q :=
  nineSeparated (fun T S sep e => discharge T S sep (cover T S (.inl e)))
    (fun T S sep e => discharge T S sep (cover T S (.inr e))) sz lin hl four cap many dis

end NineRows
end EFL13M33Three.QuadNine

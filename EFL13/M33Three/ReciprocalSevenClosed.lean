module
public import EFL13.M33Three.ReciprocalSevenFinish
public import EFL13.M33Three.ReciprocalRow54All
public import EFL13.M33Three.ReciprocalFortyTwo
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook
open EFL13Geometry EFL13Completion QuadNine.Walk10
set_option maxHeartbeats 4800000

theorem sevenClosed {Q : Family} (lin : EFL13Geometry.Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 18)
    (pivot : ∃ p, degree Q p = 6) (low : ∀ x ∈ (upper18 Q)ᶜ, degree Q x = 3)
    (size : (upper18 Q).card = 7) (shape : ∀ T ∈ tri Q, (upper18 Q ∩ T).card = 2) :
    Colorable Q := Seven.finish Seven.full lin sz cap t pivot low size shape

def NormalSix : Prop := ∀ Q : Family, LL.Space Q → (∀ M ∈ Q, M.card ≤ 3) → count Q 3 = 18 →
    (∃ p, degree Q p = 6) → (∀ x ∈ (upper18 Q)ᶜ, degree Q x = 3) →
    (upper18 Q).card = 6 → (∀ T ∈ tri Q, (upper18 Q ∩ T).card ∈ ({1,2} : Finset ℕ)) →
    ((tri Q).filter (fun T => (upper18 Q ∩ T).card = 2)).card = 15 → ∃ r ∈ catalog, Fits Q r

theorem sixLeft (normal : NormalSix) : Small54 := by
  intro Q space cap t pivot low shape
  rcases shape with ⟨size,two⟩|⟨size,hit,n⟩
  · exact sevenClosed space.linear space.size cap t pivot low size two
  exact color space.linear space.size cap (normal Q space cap t pivot low size hit n)

theorem fortyTwoReduced {Q : Family} (normal : NormalSix) (panels : NinePanels)
    (lin : EFL13Geometry.Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 18) : Colorable Q :=
  fromNine54 panels (sixLeft normal) lin sz cap t
end EFL13M33Three.Outside.SmallBook

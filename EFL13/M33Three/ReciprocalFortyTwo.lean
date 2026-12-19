module
public import EFL13.M33Three.ReciprocalCatalog54
public import EFL13.M33Three.ReciprocalNine54
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook
open EFL13Geometry EFL13Completion QuadNine.Walk10
set_option maxHeartbeats 4800000
def Normal54 : Prop := ∀ Q : Family, LL.Space Q → (∀ M ∈ Q, M.card ≤ 3) → count Q 3 = 18 →
    (∃ p, degree Q p = 6) → (∀ x ∈ (upper18 Q)ᶜ, degree Q x = 3) →
    (((upper18 Q).card = 7 ∧ ∀ T ∈ tri Q, (upper18 Q ∩ T).card = 2) ∨
    ((upper18 Q).card = 6 ∧ (∀ T ∈ tri Q, (upper18 Q ∩ T).card ∈ ({1,2} : Finset ℕ)) ∧
        ((tri Q).filter (fun T => (upper18 Q ∩ T).card = 2)).card = 15)) → ∃ r ∈ catalog, Fits Q r

theorem narrowColor (normal : Normal54) : Small54 := by
  intro Q space cap t pivot low shape
  exact color space.linear space.size cap (normal Q space cap t pivot low shape)

theorem fortyTwo {Q : Family} (normal : Normal54) (panels : NinePanels)
    (lin : EFL13Geometry.Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 18) : Colorable Q :=
  fromNine54 panels (narrowColor normal) lin sz cap t
end EFL13M33Three.Outside.SmallBook

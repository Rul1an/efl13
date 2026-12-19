module
public import EFL13.M33Three.TenLinkedTwoDegrees
public import EFL13.M33Three.TenDomainLiftc365fee14d44136f

@[expose] public section
namespace EFL13M33Three.TenClosed58
open EFL13Geometry EFL13Completion Outside TenLinkedGrowth
theorem books : TenQuartetTransfer32cc547ef7.Books :=
  TenDomainLiftc365fee14d44136f.advance (fun x => x) ⟨⟩

theorem ten {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3) : Colorable Q := by
  apply ten_from_two_linked_classes lin t sz cap
  intro a b h mem s hs frame
  exact TenQuartetTransfer32cc547ef7.reduce lin t sz cap h mem hs frame books
end EFL13M33Three.TenClosed58

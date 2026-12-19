module
public import EFL13.M33Three.NineMatchPhysical
public import EFL13.M33Three.NineMatchColours.Conclusion
@[expose] public section

namespace EFL13M33Three.NineMatch
open EFL13Geometry EFL13Completion Outside

theorem colour_exception {Q : Family} (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (two : count Q 4 = 2)
    {A B : Line} (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 9 ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p ≤ 3)
    (small : ∀ p ∈ (A ∪ B)ᶜ, degree Q p ≤ 2) : Colorable Q :=
  physical_of_palette all_coloured lin sz cap two ha hb a b meet many low small

end EFL13M33Three.NineMatch

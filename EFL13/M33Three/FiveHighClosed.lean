module
public import EFL13.M33Three.FiveBoardAll
public import EFL13.M33Three.FiveDonors

@[expose] public section
namespace EFL13M33Three.FiveBoard
open EFL13Geometry EFL13Completion Finset BKW FiveRup

theorem highWithDonors {A B C : Line} (ha : A.card = 2) (hb : B.card = 4) (hc : C.card = 4)
    {H : Family} (size : H.card ≤ 4) (two : ∀ L ∈ H, L.card = 2)
    (start : ∀ L ∈ H, ∃ x ∈ L, x ∉ B ∩ C)
    (cap : ∀ x, count (flags A B C x) + (H.filter (fun L => x ∈ L)).card ≤ 4) :
    ∃ c : Line → Nat, (∀ L ∈ H, c L < 4) ∧ Set.InjOn c ↑H ∧ PaintRows A B C (used H c) :=
  highPairs atlas ha hb hc size two start cap
end EFL13M33Three.FiveBoard

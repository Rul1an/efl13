module
public import EFL13.M33Three.ProfileTwoAdvance
public import EFL13.M33Three.ReserveEnergy
@[expose] public section

namespace EFLNextDec10.TwoCut
open EFL13Geometry EFL13Completion EFL13M33Three.Outside.Regular
variable {A B C D E F : Family → Prop} {rs : List Row} {P : Prop}

def pure13 (F : Family → Prop) (G : Family → Prop) (Q : Family) :=
  F Q ∧ ((∀ L ∈ Q, L.card ≤ 3) → count Q 3 = 13 → G Q)

def from125 (Q : Family) := Pivot Q ∧ 125 ≤ energy Q

theorem lift13 {G : Family → Prop} {H : Family → Prop}
    (cut : ∀ {Q : Family}, Linear Q → (∀ L ∈ Q, 2 ≤ L.card) → Covers Q →
      (∀ L ∈ Q, L.card ≤ 3) → count Q 3 = 13 → G Q → ¬ Colorable Q → H Q)
    (previous : Cases rs A B C D E (pure13 F G) → P)
    (remaining : Cases rs A B C D E (pure13 F H)) : P := by
  apply previous
  intro Q sz lin cov cap mem a b c d e f
  by_cases col : Colorable Q
  · exact col
  exact remaining Q sz lin cov cap mem a b c d e
    ⟨f.1,fun small t => cut lin sz cov small t (f.2 small t) col⟩

theorem necessary125 {Q : Family} (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card) (cov : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13) (no : ¬ Colorable Q) : from125 Q := by
  by_contra fail
  exact no (Reserve.reduce125 lin sz cov cap t (fun h p => (fail ⟨h,p⟩).elim))

theorem replace_hard
    (previous : Cases (rest 42 other) A B C D E (fun Q => F Q ∧
        ((∀ L ∈ Q, L.card ≤ 3) → count Q 3 = 13 → Pivot Q ∧
          (125 ≤ energy Q ∨ Reserve.Hard Q))) → P)
    (remaining : Cases (rest 42 other) A B C D E (pure13 F from125)) : P :=
  lift13 (G:=fun Q => Pivot Q ∧ (125 ≤ energy Q ∨ Reserve.Hard Q))
    (fun lin sz cov cap t _ no => necessary125 lin sz cov cap t no) previous remaining

theorem strengthen125 (previous : Cases rs A B C D E F → P)
    (remaining : Cases rs A B C D E (pure13 F from125)) : P := by
  apply previous
  intro Q sz lin cov cap mem a b c d e f
  by_cases col : Colorable Q
  · exact col
  exact remaining Q sz lin cov cap mem a b c d e
    ⟨f,fun small t => necessary125 lin sz cov small t col⟩
end EFLNextDec10.TwoCut

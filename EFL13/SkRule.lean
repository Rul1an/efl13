module
public import EFL13.SkBundle
@[expose] public section

/-! A rule is a Lemma A* certificate or a Lemma A′ bundle certificate; both work for every
number of triples. -/
namespace EFLSK
open Finset EFLF3

abbrev Rule := Cert ⊕ BCert

def Rule.cert : Rule → Cert
  | .inl c => c
  | .inr b => b.c

def Rule.OK : Rule → Prop
  | .inl c => c.StarCheck
  | .inr b => b.Check

instance : DecidablePred Rule.OK := fun r =>
  match r with
  | .inl c => (inferInstance : Decidable c.StarCheck)
  | .inr b => (inferInstance : Decidable b.Check)

theorem rule_degenerate (r : Rule) (h : r.OK) (Q : Fam) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (hK : Q.filter (fun L => 4 ≤ L.card) = r.cert.lines) : Degenerate 12 Q := by
  cases r with
  | inl c => exact star_certificate_degenerate c h Q size linear hK
  | inr b => exact bundle_certificate_degenerate b h Q size linear hK

theorem rule_transport (r : Rule) (h : r.OK) (Q : Fam) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1) (e : Fin 13 ≃ Fin 13)
    (he : (Q.filter (fun L => 4 ≤ L.card)).image (·.image e) = r.cert.lines) : Degenerate 12 Q :=
  degenerate_of_skeleton_image r.cert.lines (fun Q' s l k => rule_degenerate r h Q' s l k) Q size linear e he

end EFLSK


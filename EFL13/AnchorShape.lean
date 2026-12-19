module
@[expose] public section
namespace EFL13Geometry

def certifiedAnchorShape (q f : Nat) : Prop :=
  (f = 1 ∧ (q = 6 ∨ q = 7)) ∨ (f = 2 ∧ q = 2)

end EFL13Geometry

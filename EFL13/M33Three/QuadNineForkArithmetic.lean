module
public import EFL13.M33Three.QuadNineMid
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork
set_option maxHeartbeats 9600000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 8192

/-- After translating the missed point to zero and doubling the original midpoint
colours, a,b,c,d are both the four partners and the four lost incident sums. -/
def listed (a b c d z : Shade) := z = a ∨ z = b ∨ z = c ∨ z = d
def obstruction (a b c d : Shade) : Prop :=
  a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
  a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
  let u := a+b+c+d
  let hit := fun i => listed a b c d i ∧ i ≠ u
  u = 0 ∨ listed a b c d u →
  (hit a ∧ hit (a+a)) ∨ (hit b ∧ hit (b+b)) ∨ (hit c ∧ hit (c+c)) ∨
  (hit d ∧ hit (d+d)) ∨ hit (a+b) ∨ hit (c+d)
instance instListed (a b c d z : Shade) : Decidable (listed a b c d z) := by
  unfold listed
  infer_instance
instance instObstruction (a b c d : Shade) : Decidable (obstruction a b c d) := by
  unfold obstruction
  dsimp only
  infer_instance

theorem finiteFork : ∀ a b c d : Shade, obstruction a b c d := by decide +kernel

theorem fork {a b c d u : Shade}
    (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) (nd : d ≠ 0)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (hu : u = 0 ∨ listed a b c d u) (sum : a+b+c+d = u)
    (collision : ∀ z, listed a b c d z → z ≠ u → listed a b c d (z+z) → z+z ≠ u → False)
    (left : listed a b c d (a+b) → a+b ≠ u → False)
    (right : listed a b c d (c+d) → c+d ≠ u → False) : False := by
  subst u
  rcases finiteFork a b c d na nb nc nd ab ac ad bc bd cd hu with t|t|t|t|t|t
  · exact collision a t.1.1 t.1.2 t.2.1 t.2.2
  · exact collision b t.1.1 t.1.2 t.2.1 t.2.2
  · exact collision c t.1.1 t.1.2 t.2.1 t.2.2
  · exact collision d t.1.1 t.1.2 t.2.1 t.2.2
  · exact left t.1 t.2
  · exact right t.1 t.2
end EFL13M33Three.QuadNine.Fork

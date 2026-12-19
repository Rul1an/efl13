module
public import EFL13.M33Three.QuadNinePatch
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
set_option maxHeartbeats 4000000
def need (a : ℕ) := 5 - 2*a

/-- Sorted anchored row sizes. The only possible excess over the reference
    budget 8 + 3s has no exterior triples and two saturated rows. -/
theorem threshold (a b c d s : ℕ)
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (cap : d ≤ 4) (many : 8 ≤ a+b+c+d+s) :
    8 + 3*s < need a + need b + need c + need d ↔
      a = 0 ∧ b = 0 ∧ c = 4 ∧ d = 4 ∧ s = 0 := by
  unfold need
  omega

theorem limit {F : Finset Line} {L : Line} {c : Line → Fin 13} {R : Point → Board}
    (K : Patch F L c R) {x y : Point} (hx : x ∈ L) (hy : y ∈ L)
    (ne : x ≠ y) (zx : r F L x = 0) (zy : r F L y = 0) :
    10 ≤ (R x ∪ R y).card := by
  have dis : Disjoint (R x) (R y) :=
    disjoint_left.mpr fun z a b => ne (K.separate _ hx _ hy z a b)
  rw [card_union_of_disjoint dis]
  have p := K.cover x hx
  have q := K.cover y hy
  omega

end EFL13M33Three.QuadNine

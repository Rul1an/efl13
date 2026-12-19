module
public import EFL13.M33Three.QuadNineDemand
@[expose] public section
namespace EFL13M33Three.QuadNine
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
def ask (flag : Bool) (n : ℕ) := if flag then n else 0
def lo (r : ℕ) := 8 - 3*r
def boost (c d : ℕ) := if c = 2 ∧ d = 2 then 3 else lo c
def bonus (c d : ℕ) := if c = 1 ∧ d = 1 then 7 else if c = 2 ∧ d = 2 then 4 else 0

theorem hall4 : ∀ a b c d : Fin 5, b ≤ a → c ≤ b → d ≤ c →
    8 ≤ a.val+b.val+c.val+d.val → need a + need b + need c + need d ≤ 8 →
    ∀ x y z w : Bool,
    ask x (need a) + ask y (need b) + ask z (need c) + ask w (need d) ≤
      max (max (ask x (lo a)) (ask y (lo b)))
        (max (max (ask z (boost c d)) (ask w (boost d c))) (ask (z && w) (bonus c d))) := by
  decide +kernel
end EFL13M33Three.QuadNine

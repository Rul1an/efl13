module
public import EFL13.M33Three.ReciprocalPairBudget
@[expose] public section
namespace EFL13M33Three.Outside
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

def impossible19 (a b c l : ℕ) : Prop :=
  let u := 2*(a*l) + 2*(5*b) + 4*c + a*c
  a + b + c + l = 13 → 18 ≤ 3*a + 2*b + c →
  u ≤ 4*19 → 4*u + 2*(6*a) ≤ 16*19 + 2*(a*l) + a*b →
  4*u + 2*(6*a) ≤ 16*19 + 2*(a*l) + b*(b-1) →
  2*(a*c) + a*b ≤ 2*(6*a) → False

def impossible18 (a b c l : ℕ) : Prop :=
  let w := 3*(a*l) + 3*(5*b) + 2*(4*c) + a*c
  a+b+c+l = 13 → 15 ≤ 3*a + 2*b + c →
  w + 3 ≤ 6*18 → 2*w + 3*(6*a) ≤ 12*18 + 3*(a*l) →
  w + 4*c + 3 ≤ 6*18 + a*c + c.choose 2 → False

theorem finite19 (a b c l : ℕ) (n : a + b + c + l = 13) (cap : a ≤ 4) :
    impossible19 a b c l := by
  have check : ∀ i : Fin 5, ∀ j k : Fin 14,
      impossible19 i.val j.val k.val (13-(i.val+j.val+k.val)) := by
    unfold impossible19
    decide +kernel
  have h := check ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩
  change impossible19 a b c (13-(a+b+c)) at h
  rwa [show 13-(a+b+c)=l by omega] at h

theorem finite18 (a b c l : ℕ) (n : a + b + c + l = 13) (cap : a ≤ 4) :
    impossible18 a b c l := by
  have check : ∀ i : Fin 5, ∀ j k : Fin 14,
      impossible18 i.val j.val k.val (13-(i.val+j.val+k.val)) := by
    unfold impossible18
    decide +kernel
  have h := check ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩
  change impossible18 a b c (13-(a+b+c)) at h
  rwa [show 13-(a+b+c)=l by omega] at h

end EFL13M33Three.Outside

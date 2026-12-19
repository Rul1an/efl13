module
public import EFL13.M33Three.ReciprocalCrowd
public import EFL13.M33Three.ReciprocalPairBound
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10.Few
open Finset EFLOuter
open EFL13Geometry (Family)
open Stripe3 (lit Listed)
set_option maxHeartbeats 3200000

/-- Count fourfold collisions for all second words at once, fixing the first shade. -/
def collision (D : Stripe3.Board) (roots : Rep) (k i : ℕ) : ℕ :=
  crowd D.ink 3 ((pairs roots).filter fun m => (D.ink m).testBit (D.w*i+k))

/-- The low D.w bits record forbidden second words. Higher bits can be discarded. -/
def forbidden (D : Stripe3.Board) (roots : Rep) (k : ℕ) : ℕ :=
  Stripe3.spread D.w (crowd (collision D roots k) 0 (List.range 9)) 9

def compat (D : Stripe3.Board) (roots : Rep) (k l : ℕ) : Bool :=
  !(forbidden D roots k).testBit l

variable {roots : Rep} {A T : Family} {D : Stripe3.Board} {k l : ℕ}

theorem compat_sound (ls : Listed T roots) (tr : ∀ M ∈ T, M.card = 3)
    (ra : Row firstTen A) (sa : A ⊆ net firstTen T)
    (ok : compat D roots k l = true) {g f : Line → Shade}
    (vg : ∀ M ∈ net firstTen T, lit D k M (g M))
    (vf : ∀ M ∈ net firstTen T, lit D l M (f M)) (i j : Shade) :
    (A.filter (fun L => g L = i ∧ f L = j)).card ≤ 3 := by
  by_contra! h
  let X := A.filter (fun L => g L = i ∧ f L = j)
  have big : 3 < (X.image mask).card := by
    rw [card_image_of_injective _ mask_injective]
    exact h
  have hit : (collision D roots k i.val).testBit (D.w*j.val+l) = true := by
    unfold collision
    apply many _ _ _ _ _ _ _ big
    · intro m hm
      obtain ⟨L,hL,rfl⟩ := mem_image.mp hm
      obtain ⟨a,gi,_⟩ := mem_filter.mp hL
      refine List.mem_filter.mpr ⟨free ls tr ra sa a,?_⟩
      rw [← gi]
      exact vg _ (sa a)
    · intro m hm
      obtain ⟨L,hL,rfl⟩ := mem_image.mp hm
      obtain ⟨a,_,fj⟩ := mem_filter.mp hL
      rw [← fj]
      exact vf _ (sa a)
  have bad : (forbidden D roots k).testBit l = true := by
    unfold forbidden
    refine (Stripe3.spread_bit 9).mpr ⟨j.val,j.isLt,?_⟩
    exact many _ _ _ _ {i.val} (by simp)
      (by simpa using hit) (by simp)
  simp [compat,bad] at ok

/-- Test a proposed upper bound for the forbidden second words, once per first word. -/
def screenPairs (D : Stripe3.Board) (roots : Rep) (blocked : ℕ → ℕ) : Bool :=
  (List.range D.w).all fun k =>
    ((forbidden D roots k &&& Stripe3.full D) ||| blocked k) == blocked k

theorem screenPairs_sound {blocked : ℕ → ℕ}
    (ok : screenPairs D roots blocked = true) (hk : k < D.w) (hl : l < D.w)
    (permit : (blocked k).testBit l = false) : compat D roots k l = true := by
  have eq := eq_of_beq (List.all_eq_true.mp ok k (List.mem_range.mpr hk))
  have b := congrArg (fun n : ℕ => n.testBit l) eq
  simp only [Nat.testBit_or,Nat.testBit_and,Stripe3.full,Nat.shiftLeft_eq,Nat.one_mul,
    Nat.testBit_two_pow_sub_one,decide_eq_true hl,permit,Bool.and_true,Bool.or_false] at b
  simp [compat,b]

theorem offDiag (ok : screenPairs D roots (fun n => 1 <<< n) = true)
    (hk : k < D.w) (hl : l < D.w) (ne : k ≠ l) : compat D roots k l = true := by
  apply screenPairs_sound ok hk hl
  simp [Nat.shiftLeft_eq,ne]

end EFL13M33Three.QuadNine.Walk10.Few

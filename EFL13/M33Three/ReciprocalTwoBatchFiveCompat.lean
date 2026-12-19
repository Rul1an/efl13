module
public import EFL13.M33Three.ReciprocalPairHits
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10.Few
open Finset EFLOuter
open EFL13Geometry (Family)
open Stripe3 (lit Listed)
set_option maxHeartbeats 3200000

/-- Count fivefold collisions for all second words at once, fixing the first shade. -/
def collision5 (D : Stripe3.Board) (roots : Rep) (k i : ℕ) : ℕ :=
  crowd D.ink 4 ((pairs roots).filter fun m => (D.ink m).testBit (D.w*i+k))

/-- The low D.w bits record forbidden second words. Higher bits can be discarded. -/
def forbidden5 (D : Stripe3.Board) (roots : Rep) (k : ℕ) : ℕ :=
  Stripe3.spread D.w (crowd (collision5 D roots k) 0 (List.range 9)) 9

def compat5 (D : Stripe3.Board) (roots : Rep) (k l : ℕ) : Bool :=
  !(forbidden5 D roots k).testBit l

variable {D : Stripe3.Board} {A T : Family} {roots : Rep} {k l : ℕ}

theorem compat_sound5 (ls : Listed T roots) (tr : ∀ M ∈ T, M.card = 3)
    (ra : Row firstTen A) (sa : A ⊆ net firstTen T)
    (ok : compat5 D roots k l = true) {g f : Line → Shade}
    (vg : ∀ M ∈ net firstTen T, lit D k M (g M))
    (vf : ∀ M ∈ net firstTen T, lit D l M (f M)) (i j : Shade) :
    (A.filter (fun L => g L = i ∧ f L = j)).card ≤ 4 := by
  by_contra! h
  let X := A.filter (fun L => g L = i ∧ f L = j)
  have big : 4 < (X.image mask).card := by
    rw [card_image_of_injective _ mask_injective]
    exact h
  have hit : (collision5 D roots k i.val).testBit (D.w*j.val+l) = true := by
    unfold collision5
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
  have bad : (forbidden5 D roots k).testBit l = true := by
    unfold forbidden5
    refine (Stripe3.spread_bit 9).mpr ⟨j.val,j.isLt,?_⟩
    exact many _ _ _ _ {i.val} (by simp)
      (by simpa using hit) (by simp)
  simp [compat5,bad] at ok

/-- Test a proposed upper bound for the forbidden second words, once per first word. -/
def screenPairs5 (D : Stripe3.Board) (roots : Rep) (blocked : ℕ → ℕ) : Bool :=
  (List.range D.w).all fun k =>
    ((forbidden5 D roots k &&& Stripe3.full D) ||| blocked k) == blocked k

theorem screenPairs_sound5 {blocked : ℕ → ℕ}
    (ok : screenPairs5 D roots blocked = true) (hk : k < D.w) (hl : l < D.w)
    (permit : (blocked k).testBit l = false) : compat5 D roots k l = true := by
  have eq := eq_of_beq (List.all_eq_true.mp ok k (List.mem_range.mpr hk))
  have b := congrArg (fun n : ℕ => n.testBit l) eq
  simp only [Nat.testBit_or,Nat.testBit_and,Stripe3.full,Nat.shiftLeft_eq,Nat.one_mul,
    Nat.testBit_two_pow_sub_one,decide_eq_true hl,permit,Bool.and_true,Bool.or_false] at b
  simp [compat5,b]

theorem offDiag5 (ok : screenPairs5 D roots (fun n => 1 <<< n) = true)
    (hk : k < D.w) (hl : l < D.w) (ne : k ≠ l) : compat5 D roots k l = true := by
  apply screenPairs_sound5 ok hk hl
  simp [Nat.shiftLeft_eq,ne]

theorem chooseFive (ls : Listed T roots) (tr : ∀ M ∈ T, M.card = 3)
    (ra : Row firstTen A) (sa : A ⊆ net firstTen T) (sz : A.card = 5)
    (screen : screenPairs5 D roots (fun n => 1 <<< n) = true)
    (hk : k < D.w) (hl : l < D.w) (ne : k ≠ l) {g f : Line → Shade}
    (vg : ∀ M ∈ net firstTen T, lit D k M (g M))
    (vf : ∀ M ∈ net firstTen T, lit D l M (f M)) :
    (∃ L ∈ A, ∃ M ∈ A, g L ≠ g M) ∨ (∃ L ∈ A, ∃ M ∈ A, f L ≠ f M) := by
  obtain ⟨L,lA⟩ := card_pos.mp (show 0 < A.card by omega)
  have lim := compat_sound5 ls tr ra sa (offDiag5 screen hk hl ne) vg vf (g L) (f L)
  by_contra! same
  have sub : A ⊆ A.filter (fun M => g M = g L ∧ f M = f L) := by
    intro M m
    exact mem_filter.mpr ⟨m,same.1 M m L lA,same.2 M m L lA⟩
  have := (card_le_card sub).trans lim
  omega

end EFL13M33Three.QuadNine.Walk10.Few

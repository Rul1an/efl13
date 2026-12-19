module
public import EFL13.M33Three.ReciprocalEarly
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few
open Finset EFLOuter
open EFL13Geometry (Family)
open Stripe3 (Board lit Listed)
set_option maxHeartbeats 3200000

/-- Each column is a bit. Bit i is marked when at least n+1 list entries have bit i. -/
def crowd (ink : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | 0, m :: ms => ink m ||| crowd ink 0 ms
  | n+1, m :: ms => (ink m &&& crowd ink n ms) ||| crowd ink (n+1) ms

theorem many (ink : ℕ → ℕ) (i : ℕ) (ms : List ℕ) (n : ℕ) (X : Finset ℕ)
    (sub : ∀ m ∈ X, m ∈ ms) (hits : ∀ m ∈ X, (ink m).testBit i = true)
    (large : n < X.card) : (crowd ink n ms).testBit i = true := by
  induction ms generalizing n X with
  | nil =>
    obtain ⟨m,h⟩ := card_pos.mp (show 0 < X.card by omega)
    exact False.elim (List.not_mem_nil (sub m h))
  | cons m ms ih =>
    by_cases h : m ∈ X
    · cases n with
      | zero => simp [crowd,Nat.testBit_or,hits m h]
      | succ n =>
        rw [crowd,Nat.testBit_or,Bool.or_eq_true]
        refine Or.inl ?_
        rw [Nat.testBit_and,Bool.and_eq_true]
        refine ⟨hits m h,ih n (X.erase m) ?_ (fun u e => hits _ (mem_of_mem_erase e)) ?_⟩
        · intro u e
          exact (List.mem_cons.mp (sub u (mem_of_mem_erase e))).resolve_left (mem_erase.mp e).1
        rw [card_erase_of_mem h];omega
    · have step := ih n X (fun u e => (List.mem_cons.mp (sub u e)).resolve_left
        (fun eq => h (eq ▸ e))) hits large
      cases n <;> rw [crowd,Nat.testBit_or,Bool.or_eq_true] <;> exact Or.inr step

def pairs (roots : Rep) := (gen [] 10 2 1023).filter (Stripe3.allowed roots)
variable {roots : Rep} {A T : Family} {D : Stripe3.Board} {k : ℕ}

theorem free (ls : Listed T roots) (tr : ∀ M ∈ T, M.card = 3)
    (ra : Row firstTen A) (sa : A ⊆ net firstTen T) {e : Line} (he : e ∈ A) :
    mask e ∈ pairs roots := by
  have g := genTen (ra.size e he) (ra.inside _ he) (Subset.rfl : firstTen ⊆ firstTen)
  rw [firstMask] at g
  refine List.mem_filter.mpr ⟨g,?_⟩
  rcases mem_union.mp (sa he) with t|t
  · have := tr _ t
    have := ra.size e he
    omega
  exact Stripe3.avoids ls (mem_filter.mp t).2

theorem bound (ls : Listed T roots) (tr : ∀ M ∈ T, M.card = 3)
    (ra : Row firstTen A) (sa : A ⊆ net firstTen T)
    (ink : ℕ → ℕ) (no : crowd ink 3 (pairs roots) = 0)
    (i : ℕ) (X : Family) (sub : X ⊆ A)
    (hits : ∀ L ∈ X, (ink (mask L)).testBit i = true) : X.card ≤ 3 := by
  by_contra! h
  have big : 3 < (X.image mask).card := by rw [card_image_of_injective _ mask_injective];exact h
  have hit := many ink i (pairs roots) 3 (X.image mask) (by
    intro m hm
    obtain ⟨e,he,rfl⟩ := mem_image.mp hm
    exact free ls tr ra sa (sub he)) (by
    intro m hm
    obtain ⟨e,he,rfl⟩ := mem_image.mp hm
    exact hits _ he) big
  simp [no] at hit

theorem balanced (ls : Listed T roots) (tr : ∀ M ∈ T, M.card = 3)
    (ra : Row firstTen A) (sa : A ⊆ net firstTen T)
    (no : crowd D.ink 3 (pairs roots) = 0) {g : Line → Shade}
    (valid : ∀ M ∈ net firstTen T, lit D k M (g M)) (i : Shade) :
    (A.filter (fun L => g L = i)).card ≤ 3 := by
  apply bound ls tr ra sa _ no (D.w*i.val+k) _ (filter_subset _ _)
  intro L l
  obtain ⟨m,h⟩ := mem_filter.mp l
  rw [← h]
  exact valid _ (sa m)

end EFL13M33Three.QuadNine.Walk10.Few

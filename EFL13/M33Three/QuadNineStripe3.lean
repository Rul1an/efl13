module
public import EFL13.M33Three.QuadNineFour3
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Stripe3
open EFLOuter (mask bit_mask gen)
variable {w b e f i k : ℕ}
def spread (w b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => spread w b n ||| (b >>> (w*n))

theorem spread_bit (n : ℕ) :
    (spread w b n).testBit k = true ↔ ∃ j < n, b.testBit (w*j+k) = true := by
  induction n with
  | zero => simp [spread]
  | succ n ih =>
    rw [spread,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_shiftRight]
    constructor
    · rintro (⟨j,l,h⟩|h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨j,l,h⟩
      by_cases eq : j = n
      · exact Or.inr (eq ▸ h)
      · exact Or.inl ⟨j,by omega,h⟩

theorem clash {a b : ℕ} (h : a &&& b = 0) (p : a.testBit i = true)
    (q : b.testBit i = true) : False := by
  have v := congrArg (fun n : ℕ => n.testBit i) h
  simp [Nat.testBit_and,p,q] at v

def allowed (roots : List ℕ) (m : ℕ) := roots.all (fun r => m &&& r != m)
def edges (roots : List ℕ) := roots ++ (gen [] 9 2 511).filter (allowed roots)
def Listed (T : Finset Line) (roots : List ℕ) := T.image mask = roots.toFinset

theorem avoids {T : Finset Line} {roots : List ℕ} (ls : Listed T roots)
    (h : ∀ N ∈ T, ¬ M ⊆ N) : allowed roots (mask M) = true := by
  apply List.all_eq_true.mpr
  intro r mr
  have hr := List.mem_toFinset.mpr mr
  rw [← ls] at hr
  obtain ⟨N,n,rfl⟩ := mem_image.mp hr
  apply bne_iff_ne.mpr
  intro eq
  apply h _ n
  intro x hx
  have v := congrArg (fun t : ℕ => t.testBit x.val) eq
  change (mask M &&& mask N).testBit x.val = (mask M).testBit x.val at v
  rw [Nat.testBit_and,(bit_mask M x).mpr hx,Bool.true_and] at v
  exact (bit_mask N x).mp v

theorem listed_edges {T : Finset Line} {roots : List ℕ} (ls : Listed T roots)
    (h : M ∈ net firstNine T) : mask M ∈ edges roots := by
  rcases mem_union.mp h with k|k
  · apply List.mem_append_left
    apply List.mem_toFinset.mp
    rw [← ls]
    exact mem_image_of_mem _ k
  obtain ⟨i,j⟩ := mem_filter.mp k
  obtain ⟨a,b⟩ := mem_powersetCard.mp i
  have g := genNine b a (Subset.rfl : firstNine ⊆ firstNine)
  rw [firstMask] at g
  exact List.mem_append_right _ (List.mem_filter.mpr ⟨g,avoids ls j⟩)
end Stripe3
end EFL13M33Three.QuadNine

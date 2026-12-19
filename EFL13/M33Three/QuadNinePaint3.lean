module
public import EFL13.M33Three.QuadNineStripe3
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Stripe3
open EFLOuter (mask bit_mask mask_injective)
structure Board where
  w : ℕ
  ink : ℕ → ℕ
def full (D : Board) := (1 <<< D.w) - 1
def check (roots : List ℕ) (D : Board) :=
  let es := edges roots
  es.all fun m => ((spread D.w (D.ink m) 9 &&& full D) == full D) &&
    es.all fun n => m == n || (m &&& n) == 0 || (D.ink m &&& D.ink n) == 0

def lit (D : Board) (k : ℕ) (M : Line) (v : Shade) :=
  (D.ink (mask M)).testBit (D.w*v.val+k) = true

variable {T : Finset Line} {roots : List ℕ} {D : Board} {k : ℕ}
theorem colors (ls : Listed T roots) (ok : check roots D = true)
    (live : (full D).testBit k = true) :
    ∃ c : Line → Shade, Works firstNine T c ∧ ∀ M ∈ net firstNine T, lit D k M (c M) := by
  classical
  unfold check at ok
  simp only [List.all_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at ok
  have avail (M : Line) (h : M ∈ net firstNine T) : ∃ v, lit D k M v := by
    have r := (ok _ (listed_edges ls h)).1
    have y := r
    have b := congrArg (fun z : ℕ => z.testBit k) y
    simp only [Nat.testBit_and,live,Bool.and_true] at b
    obtain ⟨j,hj,e⟩ := (spread_bit 9).mp b
    exact ⟨⟨j,hj⟩,e⟩
  let c (M : Line) := if h : M ∈ net firstNine T then Classical.choose (avail M h) else (0 : Shade)
  have pick (M : Line) (h : M ∈ net firstNine T) : lit D k M (c M) := by
    simp only [c,dite_eq_left h]
    exact Classical.choose_spec (avail M h)
  refine ⟨c,?_,pick⟩
  intro M m N n ne hit eq
  have g := (ok _ (listed_edges ls m)).2 _ (listed_edges ls n)
  rcases g with (same|zero)|sep
  · exact ne (mask_injective same)
  · obtain ⟨x,a,b⟩ := not_disjoint_iff.mp hit
    exact clash zero ((bit_mask _ x).mpr a) ((bit_mask _ x).mpr b)
  · have litM := pick M m
    rw [eq] at litM
    exact clash sep litM (pick N n)
end Stripe3
end EFL13M33Three.QuadNine

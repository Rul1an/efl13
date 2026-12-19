module
public import EFL13.M33Three.QuadNineVisit3
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Stripe3
def front (b : ℕ) : ℕ → List Ticket → List Ticket → ℕ → Bool
  | 0,xs,hs,z => walk b (xs ++ hs) z
  | n+1,xs,hs,z => visit (fun x tail =>
      front b n (neighbors x tail) (neighbors x hs) (z &&& x.2.2)) xs

theorem front_ok (b n : ℕ) {xs hs : List Ticket} {S : Finset Ticket} {z : ℕ}
    (h : front b n xs hs z = true) (size : S.card = b+n)
    (dis : Apart S) (sub : ∀ v ∈ S, v ∈ xs ∨ v ∈ hs) (high : HotOnly hs)
    (budget : charge S ≤ b) : Shared S z := by
  induction n generalizing S xs hs z with
  | zero =>
    rw [front] at h
    exact walk_ok b h size dis (fun v i => List.mem_append.mpr (sub v i))
  | succ n ih =>
    have has : ∃ v ∈ S, v ∈ xs := by
      by_contra! no
      have low : (∑ _v ∈ S, 1) ≤ charge S :=
        sum_le_sum (fun v i => high v ((sub v i).resolve_left (no v i)))
      rw [sum_const,smul_eq_mul] at low
      omega
    rw [front] at h
    obtain ⟨x,i,tail,ok,t⟩ := firstVisit h has
    apply finish i
    apply ih ok (by rw [card_erase_of_mem i,size];omega) (subapart dis x)
    · intro v e
      rcases sub v (mem_of_mem_erase e) with y|y
      · exact Or.inl (subnear dis i e (t v e y))
      · exact Or.inr (subnear dis i e y)
    · exact fun _ m => high _ (List.mem_filter.mp m).1
    · unfold charge at *
      rw [← add_sum_erase S _ i] at budget
      omega

def pass (b cut : ℕ) (rs : List Ticket) (D : Board) :=
  let hs := rs.drop cut
  hs.all (fun v => 0 < v.2.1) && front b (4-b) (rs.take cut) hs (full D)
theorem pass_ok {b cut : ℕ} {rs : List Ticket} {D : Board} {S : Finset Ticket}
    (hb : b ≤ 4) (h : pass b cut rs D = true) (size : S.card = 4) (dis : Apart S)
    (sub : ∀ v ∈ S, v ∈ rs) (budget : charge S ≤ b) : Shared S (full D) := by
  simp only [pass,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  apply front_ok b (4-b) h.2 (by omega) dis _ h.1 budget
  intro v m
  apply List.mem_append.mp
  rw [List.take_append_drop]
  exact sub v m
end Stripe3
end EFL13M33Three.QuadNine

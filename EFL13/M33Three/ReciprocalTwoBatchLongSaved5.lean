module
public import EFL13.M33Three.ReciprocalTwoBatchLongJoint5
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint
open Bundles
set_option autoImplicit false

/-- Cache indices are word/automorphism pairs, independent of the normalized
first row. Checking every saved plane once suffices across many grids. -/
def saved (g : Grid) (cache : ℕ → ℕ) :=
  test g.flag g.b cache g.l (g.n*g.n+g.m) g.groups

def planes (m n : ℕ) (b : ℕ → ℕ) (s : ℕ → List Bool)
    (cache : ℕ → ℕ) (keys : List ℕ) :=
  keys.all fun k => cache k == tail m n (b k) (s k)

theorem unionEq {a b : ℕ → ℕ} {l : List ℕ}
    (h : ∀ k ∈ l, a k = b k) : unionBits a l = unionBits b l := by
  induction l with
  | nil => rfl
  | cons k ks ih =>
    rw [unionBits,unionBits,h k List.mem_cons_self,ih (fun x hx => h _ (List.mem_cons_of_mem k hx))]

theorem fromSaved {g : Grid} {cache : ℕ → ℕ} {keys : List ℕ}
    (pool : planes g.m g.n g.b g.s cache keys = true)
    (lim : ∀ k, g.flag k = true → k ∈ keys)
    (hit : saved g cache = true) : g.check = true := by
  unfold saved test at hit
  unfold Grid.check test
  obtain ⟨all,full⟩ := Bool.and_eq_true_iff.mp hit
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,full⟩
  intro l hl
  obtain ⟨flags,mask⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all l hl)
  have e : unionBits cache l =
      unionBits (fun k => tail g.m g.n (g.b k) (g.s k)) l :=
    unionEq fun k hk => eq_of_beq
      (List.all_eq_true.mp pool k (lim k (List.all_eq_true.mp flags k hk)))
  rw [← e]
  exact Bool.and_eq_true_iff.mpr ⟨flags,mask⟩

theorem joinPlanes {m n : ℕ} {b : ℕ → ℕ} {s : ℕ → List Bool}
    {cache : ℕ → ℕ} {xs ys : List ℕ}
    (a : planes m n b s cache xs = true) (c : planes m n b s cache ys = true) :
    planes m n b s cache (xs ++ ys) = true := by
  unfold planes at *
  rw [List.all_append,a,c]
  rfl
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint

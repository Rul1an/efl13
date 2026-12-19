module
public import EFL13.M33Three.ReciprocalTwoBatchLongSaved5
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Squares
open Bundles
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {b c : ℕ → ℕ} {live : ℕ → Bool} {l d : ℕ} {xs ys : List ℕ}

/-- Only the intersection needs to be retained after a block has been checked. -/
def Certified (live : ℕ → Bool) (b c : ℕ → ℕ) (l d : ℕ) (xs : List ℕ) : Prop :=
  ∀ x ∈ xs, ∃ g : List ℕ, g.all live = true ∧ unionBits c g = 2^d-1 ∧ common b l g = x

def verify (live : ℕ → Bool) (b c : ℕ → ℕ) (l d : ℕ)
    (gs : List (List ℕ)) (xs : List ℕ) :=
  (gs.all fun g => g.all live && unionBits c g == 2^d-1) &&
    gs.map (common b l) == xs

theorem certify {gs : List (List ℕ)} (q : verify live b c l d gs xs = true) :
    Certified live b c l d xs := by
  obtain ⟨good,eq⟩ := Bool.and_eq_true_iff.mp q
  intro x hx
  rw [← eq_of_beq eq] at hx
  obtain ⟨g,mg,rfl⟩ := List.mem_map.mp hx
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp good _ mg)
  exact ⟨g,u,eq_of_beq v,rfl⟩

theorem append (p : Certified live b c l d xs) (q : Certified live b c l d ys) :
    Certified live b c l d (xs ++ ys) := by
  intro x h
  exact (List.mem_append.mp h).elim (p x) (q x)

def strip (i x : ℕ) := if x.testBit i then x else 0
def flag (live : ℕ → Bool) (b : ℕ → ℕ) (i k : ℕ) := live k && (b k).testBit i

theorem choose (i : ℕ) (p : Certified live b c l d xs) :
    ∃ gs : List (List ℕ),
      (gs.all fun g => g.all (flag live b i) && unionBits c g == 2^d-1) = true ∧
      unionBits (common b l) gs = unionBits (strip i) xs := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x tail ih =>
    obtain ⟨gs,ok,eq⟩ := ih (fun z hz => p z (List.mem_cons_of_mem _ hz))
    obtain ⟨g,gl,cover,m⟩ := p x List.mem_cons_self
    by_cases h : x.testBit i = true
    · have good : g.all (flag live b i) = true := by
        apply List.all_eq_true.mpr
        intro k hk
        exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp gl k hk,everyBit (m.symm ▸ h) k hk⟩
      refine ⟨g::gs,?_,?_⟩
      · simp [good,cover,ok]
      simp [unionBits,m,eq,strip,h]
    refine ⟨gs,ok,?_⟩
    simp [unionBits,strip,h,eq]

theorem checked {m n i : ℕ} {s : ℕ → List Bool}
    (p : Certified live b c l (n*n+m) xs)
    (exactCache : ∀ k, live k = true → c k = tail m n (b k) (s k))
    (q : unionBits (strip i) xs = 2^l-1) :
    ∃ gs, Grid.check ⟨m,l,n,flag live b i,b,s,gs⟩ = true := by
  obtain ⟨gs,ok,eq⟩ := choose i p
  refine ⟨gs,Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,beq_iff_eq.mpr (eq.trans q)⟩⟩
  intro g hg
  obtain ⟨good,full⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ hg)
  have e : unionBits c g = unionBits (fun k => tail m n (b k) (s k)) g :=
    unionEq fun k hk => exactCache k (Bool.and_eq_true_iff.mp (List.all_eq_true.mp good k hk)).1
  rw [e] at full
  exact Bool.and_eq_true_iff.mpr ⟨good,full⟩

theorem rejected : verify (fun _ => true) (fun _ => 3) (fun _ => 1) 2 1 [[0]] [2] = false :=
  by decide +kernel

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Squares

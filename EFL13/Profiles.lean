module
public import Std
@[expose] public section

/-! Completeness of the arithmetic enumeration. The coefficients in the application
are the pair costs of lines of size 3 through 13 after subtracting their line count. -/
namespace EFL13Profiles

def enumerate : List Nat → Nat → List (List Nat)
  | [], budget => if budget = 0 then [[]] else []
  | w :: ws, budget =>
      (List.range (budget / w + 1)).flatMap fun k =>
        (enumerate ws (budget - w*k)).map (k :: ·)

inductive Profile : List Nat → Nat → List Nat → Prop
  | empty : Profile [] 0 []
  | next {ws : List Nat} {s : Nat} {ks : List Nat} (w k : Nat) (hw : 0 < w)
      (rest : Profile ws s ks) : Profile (w :: ws) (w*k+s) (k :: ks)

theorem complete {ws : List Nat} {budget : Nat} {counts : List Nat}
    (h : Profile ws budget counts) : counts ∈ enumerate ws budget := by
  induction h with
  | empty => simp [enumerate]
  | @next ws s ks w k hw rest ih =>
    apply List.mem_flatMap.mpr
    refine ⟨k, List.mem_range.mpr ?_, ?_⟩
    · have hkw : k ≤ (w*k+s)/w := (Nat.le_div_iff_mul_le hw).mpr (by
        rw [Nat.mul_comm k w]; omega)
      omega
    · have heq : w*k+s-w*k = s := by omega
      rw [heq]
      exact List.mem_map.mpr ⟨ks, ih, rfl⟩

theorem sound {ws : List Nat} (pos : ∀ w ∈ ws, 0 < w) {budget : Nat}
    {counts : List Nat} (h : counts ∈ enumerate ws budget) : Profile ws budget counts := by
  induction ws generalizing budget counts with
  | nil =>
    by_cases hz : budget = 0
    · subst budget
      simp [enumerate] at h
      subst counts
      exact .empty
    · simp [enumerate, hz] at h
  | cons w ws ih =>
    have hw : 0 < w := pos w (by simp)
    obtain ⟨k, hk, hs⟩ := List.mem_flatMap.mp h
    obtain ⟨ks, ht, rfl⟩ := List.mem_map.mp hs
    have hk' : k ≤ budget / w := by have := List.mem_range.mp hk; omega
    have hmul := (Nat.le_div_iff_mul_le hw).mp hk'
    rw [Nat.mul_comm] at hmul
    have heq : w*k+(budget-w*k)=budget := by omega
    exact heq ▸ Profile.next w k hw (ih (fun x hx => pos x (by simp [hx])) ht)

def costs : List Nat := [2,5,9,14,20,27,35,44,54,65,77]
theorem costs_eq : costs = (List.range 11).map (fun i => (i+3)*(i+2)/2-1) := by decide
theorem paper_iff {budget : Nat} {counts : List Nat} :
    counts ∈ enumerate costs budget ↔ Profile costs budget counts :=
  ⟨sound (by decide), complete⟩

def weight : List Nat → List Nat → Nat
  | w :: ws, k :: ks => w*k + weight ws ks
  | _, _ => 0

theorem of_weight {ws counts : List Nat} (hlen : ws.length = counts.length)
    (pos : ∀ w ∈ ws, 0 < w) : Profile ws (weight ws counts) counts := by
  induction ws generalizing counts with
  | nil =>
    cases counts with
    | nil => exact .empty
    | cons k ks => simp at hlen
  | cons w ws ih =>
    cases counts with
    | nil => simp at hlen
    | cons k ks =>
      exact .next w k (pos w (by simp))
        (ih (by simpa using hlen) (fun x hx => pos x (by simp [hx])))

theorem listed_of_pair_count (counts : List Nat) (m : Nat) (len : counts.length = 11)
    (pairs : weight costs counts + m = 78) : counts ∈ enumerate costs (78-m) := by
  have h : Profile costs (weight costs counts) counts :=
    of_weight (by simpa [costs] using len.symm) (by decide)
  have heq : 78-m = weight costs counts := by omega
  rw [heq]
  exact complete h

end EFL13Profiles

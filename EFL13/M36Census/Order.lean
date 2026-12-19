module
public import EFL13.M34.SpokeResult
@[expose] public section

namespace EFLM36Census
open Finset EFL13Geometry EFLThreeFivesM25 EFL13RankSixCatalogue
abbrev Point := Fin 13

/-- At each step break equal keys by preferring neighbours of the selected point. -/
def refineKey {α : Type*} (adj : α → α → Bool) (x : α) (key : α → Nat) (y : α) :=
  2*key y+(adj x y).toNat

inductive Ranked {α : Type*} (adj : α → α → Bool) : (α → Nat) → List α → Prop
  | nil (key) : Ranked adj key []
  | cons {x xs key} (top : ∀ y ∈ xs, key y ≤ key x)
      (next : Ranked adj (refineKey adj x key) xs) : Ranked adj key (x :: xs)

theorem ranked_exists {α : Type*} [DecidableEq α] (adj : α → α → Bool) (S : Finset α)
    (key : α → Nat) : ∃ xs : List α, xs.Nodup ∧ xs.toFinset = S ∧ Ranked adj key xs := by
  classical
  induction S using Finset.strongInduction generalizing key with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · exact ⟨[],by simp,by simp,.nil _⟩
    obtain ⟨x,xx,maxi⟩ := S.exists_max_image key ne
    obtain ⟨xs,nd,eq,rest⟩ := ih (S.erase x) (erase_ssubset xx) (refineKey adj x key)
    have h (y) : y ∈ xs ↔ y ∈ S.erase x := by rw [← eq, List.mem_toFinset]
    exact ⟨x::xs,List.nodup_cons.mpr ⟨fun m => (mem_erase.mp ((h x).mp m)).1 rfl,nd⟩,
      by simp [eq,xx],.cons (fun y m => maxi y (mem_of_mem_erase ((h y).mp m))) rest⟩

theorem ranked_sorted {α : Type*} {adj : α → α → Bool} {key : α → Nat} {xs : List α}
    (h : Ranked adj key xs) : xs.Pairwise (fun i j => key j ≤ key i) := by
  induction h with
  | nil => simp
  | @cons x xs key top rest ih =>
    refine List.pairwise_cons.mpr ⟨top,ih.imp ?_⟩
    intro i j ord
    change 2 * key j + (adj x j).toNat ≤ 2 * key i + (adj x i).toNat at ord
    have hi : (adj x i).toNat ≤ 1 := by cases adj x i <;> decide
    omega

theorem neighbour_first {α : Type*} {adj : α → α → Bool} {key : α → Nat} {x : α} {xs : List α}
    (h : Ranked adj key (x::xs)) : xs.Pairwise (fun i j => key i = key j → adj x j = true → adj x i = true) := by
  cases h with
  | cons _ rest =>
    apply (ranked_sorted rest).imp
    intro i j h e fj
    change 2 * key j + (adj x j).toNat ≤ 2 * key i + (adj x i).toNat at h
    cases fi : adj x i <;> simp_all [Bool.toNat]

def adjacent (G : Family) (x y : Point) := decide (({x,y} : EFL13Geometry.Line) ∈ G)

theorem normalized_listing (G : Family) :
    ∃ xs : List Point, xs.Nodup ∧ xs.toFinset = univ ∧ Ranked (adjacent G) (deg G) xs :=
  ranked_exists _ _ _

end EFLM36Census

module
public import EFL13.Rainbow8.Normalize
@[expose] public section
namespace EFLRainbow8

def compatible (a b : Nat) := (a == b) || !incident a b

def matchCheck : List Nat → List Nat → Bool
  | [], seen => perfects.any fun m => seen.all fun a => m.2.contains a
  | a::rest, seen => matchCheck rest seen &&
      (!(seen.all (compatible a)) || matchCheck rest (a::seen))

private theorem extend_from (m : Finset Nat) (dis : ∀ a ∈ m, ∀ b ∈ m, compatible a b = true)
    (xs seen : List Nat) (kept : ∀ a ∈ seen, a ∈ m)
    (domain : ∀ a ∈ m, a ∈ seen ∨ a ∈ xs) (ok : matchCheck xs seen = true) :
    ∃ row ∈ perfects, ∀ a ∈ m, a ∈ row.2 := by
  induction xs generalizing seen with
  | nil =>
    obtain ⟨row,hr,sub⟩ := List.any_eq_true.mp ok
    exact ⟨row,hr,fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp sub a (by simpa using domain a ha))⟩
  | cons x xs ih =>
    obtain ⟨skip,take⟩ := Bool.and_eq_true_iff.mp ok
    by_cases hx : x ∈ m
    · have hallow : seen.all (compatible x) = true :=
        List.all_eq_true.mpr (fun b hb => dis x hx b (kept b hb))
      apply ih (x::seen) (by simpa using And.intro hx kept) _ (by simpa [hallow] using take)
      intro a ha
      rcases domain a ha with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp h with rfl | inxs
        · exact Or.inl (by simp)
        · exact Or.inr inxs
    · apply ih seen kept _ skip
      intro a ha
      rcases domain a ha with h | h
      · exact Or.inl h
      · exact Or.inr ((List.mem_cons.mp h).resolve_left (fun eq => hx (eq ▸ ha)))
set_option maxHeartbeats 0 in
private theorem exhaustive : matchCheck edges [] = true := by decide +kernel

theorem extend (m : Finset Nat) (edgesOnly : ∀ a ∈ m, a ∈ edges)
    (dis : ∀ a ∈ m, ∀ b ∈ m, compatible a b = true) :
    ∃ row ∈ perfects, ∀ a ∈ m, a ∈ row.2 :=
  extend_from m dis edges [] (by simp) (fun a ha => Or.inr (edgesOnly a ha)) exhaustive
end EFLRainbow8

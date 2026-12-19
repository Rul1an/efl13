module
public import EFL13.M33Three.FiveVacancyTarget
public import EFL13.M33Three.FiveVacancyFour

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset EFLOuter8 EFLMask
set_option maxRecDepth 8192
def Remaining : Prop :=
  ∀ n ∈ allSpaces, 42 ≤ n.1 → n.1 ≤ 65 → CoversRows (sys n.2)

theorem scope {n : Nat × List Nat} (m : n ∈ allSpaces) (h : Need (sys n.2)) :
    38 ≤ n.1 ∧ n.1 ≤ 65 := by
  have large : ∀ r ∈ allSpaces, r.1 < 37 → ∃ x ∈ r.2, 3 < (decode 8 x).card := by
    decide +kernel
  have apart : ∀ r ∈ allSpaces, 65 < r.1 →
      ∀ a ∈ r.2, (decode 8 a).card = 3 → ∀ b ∈ r.2, (decode 8 b).card = 3 →
        a ≠ b → Disjoint (decode 8 a) (decode 8 b) := by decide +kernel
  constructor
  · by_contra small
    by_cases special : n.1 = 37
    · have eq : ∀ r ∈ allSpaces, r.1 = 37 →
          r.2 = [7,25,42,76,112,146,164,193,33,66,20,136] := by decide +kernel
      have few := h.2.1
      rw [eq n m special] at few
      exact (by decide +kernel : ¬ (trip (sys [7,25,42,76,112,146,164,193,33,66,20,136])).card ≤ 7) few
    obtain ⟨x,hx,big⟩ := large n m (by omega)
    exact (not_lt_of_ge (h.1 _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)))) big
  · by_contra high
    obtain ⟨a,p,b,q,ne,hit⟩ := h.2.2
    obtain ⟨ma,ca⟩ := mem_filter.mp p
    obtain ⟨mb,cb⟩ := mem_filter.mp q
    obtain ⟨x,hx,rfl⟩ := inSystem ma
    obtain ⟨y,hy,rfl⟩ := inSystem mb
    exact hit (apart n m (by omega) x hx ca y hy cb (fun e => ne (congrArg (decode 8) e)))

theorem tablesOfRemaining (rest : Remaining) : Tables := by
  intro n m h
  obtain ⟨lo,hi⟩ := scope m h
  by_cases t : 42 ≤ n.1
  · exact rest n m t hi
  have key : ∀ r ∈ allSpaces, 38 ≤ r.1 → r.1 < 42 →
      r.2 = [7,25,42,52,76,82,97,129,130,132,136,144,160,192] ∨
      r.2 = [7,25,42,52,76,82,161,65,130,132,136,144,96,192] ∨
      r.2 = [7,25,42,52,76,146,193,33,66,132,136,80,96,160] ∨
      r.2 = [7,25,42,76,112,146,164,33,65,129,66,20,136,192] := by decide +kernel
  rcases key n m lo (by omega) with e|e|e|e
  · rw [e];exact rows38
  · rw [e];exact rows39
  · rw [e];exact rows40
  · rw [e];exact rows41

theorem fromRemaining {F L} (S : Scene F L) (rest : Remaining) :
    EFL13Completion.Colorable F := reduce S (tablesOfRemaining rest)

end EFL13M33Three.Vacancy

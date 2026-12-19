module
public import EFL13.M33Three.SixCycleCheck
public import EFL13.Critical
@[expose] public section

namespace EFL13M33Three.FreeColour
open EFL13Geometry EFL13Completion EFL13M33Stars EFL13RankSixCatalogue Finset

/-- Each represented line receives the index of a containing colour class. -/
def check (ms : List Nat) (groups : List (List Nat)) (k : Nat) :=
  decide (groups.length ≤ k) && ms.all groups.flatten.contains &&
    groups.all (fun g => g.all (fun a => g.all (fun b => a == b || a &&& b == 0)))

theorem certified {ms : List Nat} {groups : List (List Nat)} {k : Nat}
    (h : check ms groups k = true) : EFLCritical.Colorable (decoded ms) k := by
  classical
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have placement (L : Line) (hl : L ∈ decoded ms) :
      ∃ i : Fin groups.length, ∃ a ∈ groups[i], line a = L := by
    obtain ⟨a,ha,eq⟩ : ∃ a ∈ ms, line a = L := by simpa [decoded] using hl
    obtain ⟨g,hg,mem⟩ := List.mem_flatten.mp (List.contains_iff_mem.mp (List.all_eq_true.mp h.1.2 a ha))
    obtain ⟨i,hi,eqg⟩ := List.getElem_of_mem hg
    exact ⟨⟨i,hi⟩,a,eqg ▸ mem,eq⟩
  let c (L : Line) := if hl : L ∈ decoded ms then ((placement L hl).choose).val else 0
  refine ⟨c,?_,?_⟩
  · intro L hl
    simpa [c,hl] using lt_of_lt_of_le ((placement L hl).choose.isLt) h.1.1
  · intro L hl M hm ne meet eq
    simp only [c,dite_eq_left hl,dite_eq_left hm] at eq
    have same := Fin.ext eq
    obtain ⟨a,ha,rfl⟩ := (placement L hl).choose_spec
    obtain ⟨b,hb,eb⟩ := (placement M hm).choose_spec
    rw [← same] at hb
    have proper := List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp h.2 _ (List.getElem_mem _)) a ha) b hb
    rcases Bool.or_eq_true_iff.mp proper with id | dis
    · exact ne ((congrArg line (beq_iff_eq.mp id)).trans eb)
    · obtain ⟨x,hx⟩ := meet
      obtain ⟨xa,xb⟩ := mem_inter.mp hx
      rw [← eb] at xb
      have bit := congrArg (fun n : Nat => n.testBit x.val) (beq_iff_eq.mp dis)
      simp [Nat.testBit_and,mem_line.mp xa,mem_line.mp xb] at bit

/-- Put a disjoint family of new lines into the thirteenth colour. All remaining
lines may be taken from any already twelve-coloured extension. -/
theorem add_disjoint {Q F D : Family} (sub : Q ⊆ F ∪ D)
    (dis : ∀ L ∈ D, ∀ M ∈ D, L ≠ M → Disjoint L M)
    (paint : EFLCritical.Colorable F 12) : Colorable Q := by
  classical
  obtain ⟨c,bound,proper⟩ := paint
  let f (L : ↥Q) : Fin 13 := if hd : L.val ∈ D then 12 else
    ⟨c L.val, Nat.lt_trans (bound _ ((mem_union.mp (sub L.property)).resolve_right hd)) (by decide)⟩
  refine ⟨f,?_⟩
  intro L M ne meet eq
  have diff : L.val ≠ M.val := fun h => ne (Subtype.ext h)
  obtain ⟨x,xl,xm⟩ := meet
  have val := congrArg Fin.val eq
  by_cases ld : L.val ∈ D
  · by_cases md : M.val ∈ D
    · exact (disjoint_left.mp (dis _ ld _ md diff)) xl xm
    · have h := bound _ ((mem_union.mp (sub M.property)).resolve_right md)
      simp [f,ld,md] at val
      omega
  · have l := (mem_union.mp (sub L.property)).resolve_right ld
    by_cases md : M.val ∈ D
    · have h := bound _ l
      simp [f,ld,md] at val
      omega
    · have m := (mem_union.mp (sub M.property)).resolve_right md
      exact proper _ l _ m diff ⟨x,mem_inter.mpr ⟨xl,xm⟩⟩ (by simpa [f,ld,md] using val)
end EFL13M33Three.FreeColour

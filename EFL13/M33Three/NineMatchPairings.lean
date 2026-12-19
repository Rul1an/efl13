module
public import EFL13.M33Three.NineMatchCheck
@[expose] public section

namespace EFL13M33Three.NineMatch

/-- The matching enumeration covers any fixed-point-free involution on a finite list
and chooses one orientation per pair. -/
theorem pairings_complete (xs : List Nat) (mate : Nat → Nat) (nd : xs.Nodup)
    (closed : ∀ i ∈ xs, mate i ∈ xs) (inv : ∀ i ∈ xs, mate (mate i) = i)
    (free : ∀ i ∈ xs, mate i ≠ i) :
    ∃ p ∈ pairings xs,
      (∀ a ∈ p, a.1 ∈ xs ∧ a.2 = mate a.1) ∧
      ∀ i ∈ xs, ∃ a ∈ p, a.1 = i ∨ a.2 = i := by
  cases xs with
  | nil => exact ⟨[],by simp [pairings],by simp,by simp⟩
  | cons x tail =>
    let y := mate x
    have hx : x ∈ x :: tail := List.mem_cons_self
    have nx : x ∉ tail := (List.nodup_cons.mp nd).1
    have nt := (List.nodup_cons.mp nd).2
    have hy : y ∈ tail := (List.mem_cons.mp (closed x hx)).resolve_left (free x hx)
    have back : mate y = x := inv x hx
    let rest := tail.erase y
    have rem (i) : i ∈ rest ↔ i ≠ y ∧ i ∈ tail := nt.mem_erase_iff
    have old {i} (hi : i ∈ rest) : i ∈ x :: tail := List.mem_cons_of_mem _ ((rem _).mp hi).2
    have stable (i) (hi : i ∈ rest) : mate i ∈ rest := by
      have twice := inv i (old hi)
      have yi : mate i ≠ y := by
        intro eq
        rw [eq,back] at twice
        exact nx (twice ▸ ((rem _).mp hi).2)
      have xi : mate i ≠ x := by
        intro eq
        rw [eq] at twice
        exact ((rem _).mp hi).1 twice.symm
      exact (rem _).mpr ⟨yi,(List.mem_cons.mp (closed i (old hi))).resolve_left xi⟩
    obtain ⟨pairs,hp,legal,cover⟩ := pairings_complete rest mate (nt.erase _) stable
      (fun i hi => inv i (old hi)) (fun i hi => free i (old hi))
    refine ⟨(x,y)::pairs,?_,?_,?_⟩
    · rw [pairings]
      exact List.mem_flatMap.mpr ⟨y,hy,List.mem_map.mpr ⟨pairs,hp,rfl⟩⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact ⟨hx,rfl⟩
      · exact ⟨old (legal a h).1,(legal a h).2⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | ht
      · exact ⟨_,List.mem_cons_self,Or.inl rfl⟩
      by_cases eq : i = y
      · exact ⟨_,List.mem_cons_self,Or.inr eq.symm⟩
      obtain ⟨a,ha,hit⟩ := cover i ((rem _).mpr ⟨eq,ht⟩)
      exact ⟨a,List.mem_cons_of_mem _ ha,hit⟩
termination_by xs.length
decreasing_by
  subst_vars
  have le : (tail.erase (mate x)).length ≤ tail.length := List.length_erase_le
  simp_all

end EFL13M33Three.NineMatch

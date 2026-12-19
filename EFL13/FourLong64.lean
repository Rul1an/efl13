module
public import EFL13.W3_3_4_4
public import EFL13.EdgeCounts
@[expose] public section

namespace EFL4Long
open EFLFour Finset
open EFL13Geometry (Linear Covers count)
open EFLPairs.Exact13 (excess excess_count)

theorem color_3344_named (F : Family) (A : Anchors) (inj : Function.Injective A)
    (anchored : ∀ i, A i ∈ F ∧ 3 ≤ (A i).card)
    (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F)
    (cover : ∀ L ∈ F, 3 ≤ L.card → ∃ j, A j = L)
    (wEq : widths (A 0) (A 1) (A 2) (A 3) = ⟨3,3,4,4⟩) :
    ∃ c, EFLPairs.Proper F c := by
  have al : LinearAnchors A := fun i j ne =>
    linear _ (anchored i).1 _ (anchored j).1 (fun eq => ne (inj eq))
  have geo := geometry_of_anchors al
  rw [wEq] at geo
  exact coloured_of_realized F A _ inj anchored size linear cover wEq
    (profile_3_3_4_4 _ (wanted_of_shape geo))

/-- The two-triple, two-quad profile, with any subset of the available pair
lines. Its complete linear spaces have 64 lines. -/
theorem color_3344 (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F)
    (nt : count F 3 = 2) (nq : count F 4 = 2) (cap : ∀ L ∈ F, L.card ≤ 4) :
    ∃ c, EFLPairs.Proper F c := by
  let T := F.filter fun L => L.card = 3
  let Q := F.filter fun L => L.card = 4
  obtain ⟨A,B,ab,t⟩ := card_eq_two.mp (show T.card = 2 from nt)
  obtain ⟨C,D,cd,q⟩ := card_eq_two.mp (show Q.card = 2 from nq)
  obtain ⟨a,asz⟩ := mem_filter.mp (show A ∈ T by rw [t]; simp)
  obtain ⟨b,bsz⟩ := mem_filter.mp (show B ∈ T by rw [t]; simp)
  obtain ⟨c,csz⟩ := mem_filter.mp (show C ∈ Q by rw [q]; simp)
  obtain ⟨d,dsz⟩ := mem_filter.mp (show D ∈ Q by rw [q]; simp)
  have ac : A ≠ C := fun h => by rw [h] at asz; omega
  have ad : A ≠ D := fun h => by rw [h] at asz; omega
  have bc : B ≠ C := fun h => by rw [h] at bsz; omega
  have bd : B ≠ D := fun h => by rw [h] at bsz; omega
  have inj : Function.Injective (four A B C D) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [four,Ne.symm ab,Ne.symm ac,
      Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]
  have anchored : ∀ i, four A B C D i ∈ F ∧ 3 ≤ (four A B C D i).card := by
    intro i
    fin_cases i
    · exact ⟨a,asz.ge⟩
    · exact ⟨b,bsz.ge⟩
    · exact ⟨c,by change 3 ≤ C.card; omega⟩
    · exact ⟨d,by change 3 ≤ D.card; omega⟩
  have w : widths (four A B C D 0) (four A B C D 1) (four A B C D 2) (four A B C D 3) =
      ⟨3,3,4,4⟩ := by simp [widths,four,asz,bsz,csz,dsz]
  apply color_3344_named F (four A B C D) inj anchored size linear _ w
  intro L hl big
  have hi := cap L hl
  rcases (show L.card = 3 ∨ L.card = 4 by omega) with three | fourLen
  · have inT : L ∈ T := mem_filter.mpr ⟨hl,three⟩
    rw [t] at inT
    rcases (by simpa only [mem_insert,mem_singleton] using inT : L = A ∨ L = B) with rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  · have inQ : L ∈ Q := mem_filter.mpr ⟨hl,fourLen⟩
    rw [q] at inQ
    rcases (by simpa only [mem_insert,mem_singleton] using inQ : L = C ∨ L = D) with rfl | rfl
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

theorem complete_3344_has_64 (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F)
    (nt : count F 3 = 2) (nq : count F 4 = 2) (cap : ∀ L ∈ F, L.card ≤ 4) :
    F.card = 64 := by
  have total := excess_count F size linear cover
  have local_eq : (∑ L ∈ F, excess L) =
      ∑ L ∈ F, ((if L.card = 3 then 2 else 0) + (if L.card = 4 then 5 else 0)) := by
    apply sum_congr rfl
    intro L hl
    have lo := size L hl
    have hi := cap L hl
    rcases (show L.card = 2 ∨ L.card = 3 ∨ L.card = 4 by omega) with e | e | e
    · simp [excess,e]
    · simp [excess,e]
    · simp [excess,e,show Nat.choose 4 2 = 6 by decide]
  rw [sum_add_distrib,← sum_filter,← sum_filter] at local_eq
  simp only [sum_const,nsmul_eq_mul] at local_eq
  change (∑ L ∈ F, excess L) = count F 3 * 2 + count F 4 * 5 at local_eq
  omega

end EFL4Long

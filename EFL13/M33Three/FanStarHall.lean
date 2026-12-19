module
public import EFL13.M33Three.FanHall
@[expose] public section
namespace EFLFan
open Finset
variable {I C : Type} [DecidableEq I] [DecidableEq C]
set_option maxHeartbeats 800000
private theorem submodStar (f : I → Finset C) (S R : Finset I) :
    (offer f (S ∪ R)).card + (offer f (S ∩ R)).card ≤
    (offer f S).card + (offer f R).card := by
  have eq : offer f (S ∪ R) = offer f S ∪ offer f R := by
    ext x; simp only [offer,mem_biUnion,mem_union]; grind
  have sub : offer f (S ∩ R) ⊆ offer f S ∩ offer f R := by
    intro x h
    obtain ⟨i,hi,xi⟩ := mem_biUnion.mp h
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,(mem_inter.mp hi).1,xi⟩,
      mem_biUnion.mpr ⟨i,(mem_inter.mp hi).2,xi⟩⟩
  rw [eq,← card_union_add_card_inter (offer f S) (offer f R)]
  exact Nat.add_le_add_left (card_le_card sub) _

variable {f : I → Finset C} {S : Finset I} {d : ℕ}

omit [DecidableEq I] in
theorem frequentStar (many : ∀ R : Finset I, 2 * R.card ≤ (∑ i ∈ R, (f i).card) + 1) (short : (offer f S).card < S.card) :
    ∃ b ∈ offer f S, 2 < (S.filter fun i => b ∈ f i).card := by
  by_contra! h
  have two := sum_le_sum h
  have count : (∑ b ∈ offer f S, (S.filter fun i => b ∈ f i).card) =
      ∑ i ∈ S, (f i).card := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    have eq : (offer f S).filter (· ∈ f i) = f i := by
      ext c
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hc => mem_biUnion.mpr ⟨i,hi,hc⟩)
    rw [← card_filter,eq]
  rw [count,sum_const,smul_eq_mul] at two
  have := many S
  omega

variable [Fintype I] [Fintype C]
private theorem unusedStar (room : Fintype.card I ≤ Fintype.card C)
    (ok : Good f d) (pos : 0 < d) {M : Finset I}
    (worst : Tight f d M) (largest : ∀ R, Tight f d R → R.card ≤ M.card) :
    ∃ a : C, ∀ R, Tight f d R → a ∉ offer f R := by
  have less : (offer f M).card < (univ : Finset C).card := by
    have c := card_le_univ M
    rw [card_univ]
    unfold Tight at worst
    omega
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card less
  refine ⟨a,fun R hr => ?_⟩
  have h : Tight f d (M ∪ R) := by
    have z := submodStar f M R
    have k := card_union_add_card_inter M R
    have i := ok (M ∩ R)
    have u := ok (M ∪ R)
    unfold Tight at *
    omega
  have eq := eq_of_subset_of_card_le subset_union_left (largest _ h)
  have ss : R ⊆ M := eq ▸ (show R ⊆ M ∪ R from subset_union_right)
  exact fun ha' => ha (biUnion_subset_biUnion_of_subset_left f ss ha')

/-- Hall's condition can be reached by two-colour exchanges.
The admissible list systems need not be explicitly enumerated. -/
theorem obtain_star_hall (P : (I → Finset C) → Prop) (room : Fintype.card I ≤ Fintype.card C)
    (many : ∀ f, P f → ∀ R : Finset I, 2 * R.card ≤ (∑ i ∈ R, (f i).card) + 1)
    (swap : ∀ f, P f → ∀ (S : Finset I) (a b : C), a ∉ offer f S →
      2 < (S.filter fun i => b ∈ f i).card → ∃ g, P g ∧ Change f g a b S)
    (start : ∃ f, P f) :
    ∃ f, P f ∧ ∃ c : I → C, Function.Injective c ∧ ∀ i, c i ∈ f i := by
  classical
  have step (n : ℕ) (f : I → Finset C) (hf : P f) (good : Good f n) :
      ∃ g, P g ∧ Good g 0 := by
    induction n generalizing f with
    | zero => exact ⟨f,hf,good⟩
    | succ n ih =>
      let bad := univ.filter (Tight f (n+1))
      by_cases existsBad : bad.Nonempty
      · obtain ⟨S,hs,hmin⟩ := exists_min_image bad card existsBad
        obtain ⟨M,hm,hmax⟩ := exists_max_image bad card existsBad
        have tight : Tight f (n+1) S := (mem_filter.mp hs).2
        obtain ⟨a,free⟩ := unusedStar room good (Nat.succ_pos _) ((mem_filter.mp hm).2)
          (fun R t => hmax R (mem_filter.mpr ⟨mem_univ _,t⟩))
        obtain ⟨b,_,mult⟩ := frequentStar (many f hf) (S:=S) (by unfold Tight at tight; omega)
        obtain ⟨g,hg,h⟩ := swap f hf S a b (free S tight) mult
        exact ih g hg (improves good (Nat.succ_pos _) tight
          (fun R t => hmin R (mem_filter.mpr ⟨mem_univ _,t⟩)) free h)
      · apply ih f hf
        intro R
        have strict : ¬Tight f (n+1) R := fun t => existsBad ⟨R,mem_filter.mpr ⟨mem_univ _,t⟩⟩
        have := good R
        unfold Tight at strict
        omega
  obtain ⟨f,hf⟩ := start
  obtain ⟨g,hg,h⟩ := step (Fintype.card I) f hf (fun S => by have := card_le_univ S; omega)
  exact ⟨g,hg,(all_card_le_biUnion_card_iff_existsInjective' g).mp (fun S => h S)⟩

end EFLFan

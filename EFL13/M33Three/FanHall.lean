module
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Max
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section

namespace EFLFan
open Finset
variable {I C : Type} [DecidableEq I] [DecidableEq C]
set_option maxHeartbeats 800000

def offer (f : I → Finset C) (S : Finset I) := S.biUnion f
def Good (f : I → Finset C) (d : ℕ) := ∀ S, S.card ≤ (offer f S).card + d
def Tight (f : I → Finset C) (d : ℕ) (S : Finset I) := S.card = (offer f S).card + d

private theorem submod (f : I → Finset C) (S R : Finset I) :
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

/-- A local exchange puts a new colour on a smallest tight set without losing
any of its old colours. Outside that set it need only preserve all other colours. -/
structure Change (f g : I → Finset C) (a b : C) (S : Finset I) : Prop where
  get : a ∈ offer g S
  keep : b ∈ offer g S
  other : ∀ i c, c ∈ f i → c ≠ a → c ≠ b → c ∈ g i
  either : ∀ i, a ∈ f i ∨ b ∈ f i → a ∈ g i ∨ b ∈ g i

variable {f g : I → Finset C} {S R : Finset I} {d : ℕ} {a b : C}

omit [DecidableEq I] in
private theorem change_loss (h : Change f g a b S) (R : Finset I) :
    (offer f R).card ≤ (offer g R).card + 1 ∧
    (a ∉ offer f R → (offer f R).card ≤ (offer g R).card) := by
  have other : ∀ x ∈ offer f R, x ≠ a → x ≠ b → x ∈ offer g R := by
    intro x hx xa xb
    obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,hi,h.other i x xi xa xb⟩
  have both : a ∈ offer f R ∨ b ∈ offer f R → a ∈ offer g R ∨ b ∈ offer g R := by
    intro hit
    obtain ⟨i,hi,hx⟩ : ∃ i ∈ R, a ∈ f i ∨ b ∈ f i := by
      simp only [offer,mem_biUnion] at hit
      grind
    rcases h.either i hx with ha|hb
    · exact .inl (mem_biUnion.mpr ⟨i,hi,ha⟩)
    · exact .inr (mem_biUnion.mpr ⟨i,hi,hb⟩)
  by_cases ha : a ∈ offer f R
  · refine ⟨?_,fun no => (no ha).elim⟩
    rcases both (.inl ha) with p|p
    · have sub : offer f R ⊆ insert b (offer g R) := by intro x hx; simp only [mem_insert]; grind
      exact (card_le_card sub).trans (card_insert_le _ _)
    · have sub : offer f R ⊆ insert a (offer g R) := by intro x hx; simp only [mem_insert]; grind
      exact (card_le_card sub).trans (card_insert_le _ _)
  have le : (offer f R).card ≤ (offer g R).card := by
    by_cases sub : offer f R ⊆ offer g R
    · exact card_le_card sub
    have old : b ∈ offer f R := by
      by_contra hb
      apply sub
      intro x hx
      exact other x hx (fun e => ha (e ▸ hx)) (fun e => hb (e ▸ hx))
    have missing : b ∉ offer g R := by
      intro hb
      apply sub
      intro x hx
      by_cases xb : x=b
      · exact xb.symm ▸ hb
      exact other x hx (fun e => ha (e ▸ hx)) xb
    have aa := (both (.inr old)).resolve_right missing
    have inc : insert a (offer f R) ⊆ insert b (offer g R) := by
      intro x hx; simp only [mem_insert] at *; grind
    have c := card_le_card inc
    rw [card_insert_of_notMem ha, card_insert_of_notMem missing] at c
    omega
  exact ⟨by omega,fun _ => le⟩

theorem improves (ok : Good f d) (pos : 0 < d) (sd : Tight f d S)
    (minimal : ∀ X, Tight f d X → S.card ≤ X.card)
    (free : ∀ X, Tight f d X → a ∉ offer f X)
    (h : Change f g a b S) : Good g (d-1) := by
  intro R
  by_contra! bad
  have sub := submod f S R
  have sizes := card_union_add_card_inter S R
  have u := ok (S ∪ R)
  have i := ok (S ∩ R)
  obtain ⟨loss,stable⟩ := change_loss h R
  have tight : Tight f d (S ∩ R) := by
    unfold Tight at *
    by_cases eq : (S ∪ R).card = (offer f (S ∪ R)).card + d
    · have no := free (S ∪ R) eq
      have hh := stable (fun hr => no (biUnion_subset_biUnion_of_subset_left f
        (show R ⊆ S ∪ R from subset_union_right) hr))
      omega
    · omega
  have ss : S ⊆ R := by
    have eq := eq_of_subset_of_card_le inter_subset_left (minimal _ tight)
    exact inter_eq_left.mp eq
  have incl : offer g S ⊆ offer g R := biUnion_subset_biUnion_of_subset_left g ss
  have newA := incl h.get
  have newB := incl h.keep
  have gain : offer f R ⊆ offer g R := by
    intro x hx
    by_cases xa : x = a
    · exact xa.symm ▸ newA
    by_cases xb : x = b
    · exact xb.symm ▸ newB
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨j,hj,h.other j x hxj xa xb⟩
  have old := ok R
  have le := card_le_card gain
  have no := free R (by unfold Tight; omega)
  have inc : insert a (offer f R) ⊆ offer g R := insert_subset newA gain
  have gt := card_le_card inc
  rw [card_insert_of_notMem no] at gt
  omega
omit [DecidableEq I] in
theorem frequent (many : ∀ i, 2 ≤ (f i).card) (short : (offer f S).card < S.card) :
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
  have bot := sum_le_sum (s:=S) (f:=fun _ => 2) (g:=fun i => (f i).card) (fun i _ => many i)
  rw [sum_const,smul_eq_mul] at bot
  omega

variable [Fintype I] [Fintype C]
private theorem unused (room : Fintype.card I ≤ Fintype.card C)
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
    have z := submod f M R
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
theorem obtain_hall (P : (I → Finset C) → Prop) (room : Fintype.card I ≤ Fintype.card C)
    (many : ∀ f, P f → ∀ i, 2 ≤ (f i).card)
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
        obtain ⟨a,free⟩ := unused room good (Nat.succ_pos _) ((mem_filter.mp hm).2)
          (fun R t => hmax R (mem_filter.mpr ⟨mem_univ _,t⟩))
        obtain ⟨b,_,mult⟩ := frequent (many f hf) (S:=S) (by unfold Tight at tight; omega)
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

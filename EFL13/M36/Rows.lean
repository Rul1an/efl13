module
public import EFL13.M36.ExtendRow
@[expose] public section

namespace EFLM36Star
open Finset EFL13Geometry EFL13M32Pairs EFLThreeFivesM25 LL EFLM34Overlap TutteLean EFL13TriplePalette

attribute [local instance 2500] Finset.decidableDforallFinset
abbrev Gain := Fin 13 → Fin 13 → Nat
instance (P G : Family) (x : Fin 13) (U : EFL13Geometry.Line) (gain : Fin 13 → Nat) :
    Decidable (numerical P G x U gain) := by unfold numerical; dsimp; infer_instance

def rowOK (P G : Family) (x : Fin 13) (N : EFL13Geometry.Line) (gain : Gain) :=
  decide (∀ U ∈ N.powerset, U.Nonempty → numerical P G x U (gain x))

def rowsOK (P : Family) (gain : Gain) (G : Family) : List (Fin 13) → Bool
  | [] => decide (P ⊆ G)
  | x :: xs =>
    let N := around (P \ G) x
    rowOK P G x N gain && rowsOK P gain (G ∪ rowFamily x N) xs

def sharedLower (F : Family) (c : EFL13Geometry.Line → Nat) (gain : Gain) :=
  ∀ x y, gain x y ≤ (atColors F c x ∩ atColors F c y).card

private theorem colorsGrow {F H : Family} {c d : EFL13Geometry.Line → Nat}
    (incl : F ⊆ H) (agree : ∀ L ∈ F, d L = c L) (x : Fin 13) : atColors F c x ⊆ atColors H d x := by
  intro k hk
  obtain ⟨L,lt,rfl⟩ := mem_image.mp hk
  obtain ⟨l,xl⟩ := mem_thru.mp lt
  exact mem_image.mpr ⟨L,mem_thru.mpr ⟨incl l,xl⟩,agree _ l⟩

theorem rows_sound {Q : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 3) (gain : Gain)
    (xs : List (Fin 13)) {G : Family} (sub : G ⊆ P Q)
    {c : EFL13Geometry.Line → Nat} (valid : Valid (T Q ∪ G) c)
    (paired : PairFib (T Q) c) (lower : sharedLower (T Q ∪ G) c gain)
    (ok : rowsOK (P Q) gain G xs = true) : EFL13Completion.Colorable Q := by
  induction xs generalizing G c with
  | nil =>
    apply EFLM26OneQuad.to_completion
    apply EFLCritical.restrict (F := T Q ∪ G) _ ⟨c,valid⟩
    intro L l
    by_cases two : L.card = 2
    · exact mem_union_right _ ((of_decide_eq_true ok : P Q ⊆ G) (mem_filter.mpr ⟨l,two⟩))
    · have h := g.size L l
      exact mem_union_left _ (mem_filter.mpr ⟨l,by omega⟩)
  | cons x xs ih =>
    let N := around (P Q \ G) x
    let A := rowFamily x N
    obtain ⟨check,next⟩ := Bool.and_eq_true_iff.mp ok
    have row : ProofRow (P Q) G x N (gain x) := by
      intro U u
      exact (of_decide_eq_true check : ∀ V ∈ N.powerset, V.Nonempty → numerical (P Q) G x V (gain x)) U u
    have leaf (y) (h : y ∈ N) : y ≠ x ∧ spoke x y ∈ P Q ∧ spoke x y ∉ G := by
      obtain ⟨ne,e⟩ := (mem_filter.mp h).2
      exact ⟨ne,mem_sdiff.mp e⟩
    have ins : A ⊆ P Q := by
      intro L l
      obtain ⟨y,h,rfl⟩ := mem_image.mp l
      exact (leaf _ h).2.1
    have fresh (y) (h : y ∈ N) : spoke x y ∉ T Q ∪ G := by
      rintro bad
      rcases mem_union.mp bad with t | p
      · have d := (mem_filter.mp (leaf _ h).2.1).2
        have lo := (mem_filter.mp t).2
        omega
      · exact (leaf _ h).2.2 p
    have gv : Valid G c := ⟨fun L l => valid.1 L (mem_union_right _ l),
      fun L l M m => valid.2 L (mem_union_right _ l) M (mem_union_right _ m)⟩
    obtain ⟨d,inj,free⟩ := hall_row g rk paired (fun L l => (mem_filter.mp (sub l)).2)
      gv x N (gain x) (fun y _ => lower x y) row
    obtain ⟨d',v',agr⟩ := extend_row valid (fun h => (leaf _ h).1 rfl) fresh d inj free
    have inc : T Q ∪ G ⊆ T Q ∪ (G ∪ A) := union_subset_union_right subset_union_left
    have p' : PairFib (T Q) d' := by
      intro L l M m Z z eq ez
      rw [agr _ (mem_union_left _ l),agr _ (mem_union_left _ m)] at eq
      rw [agr _ (mem_union_left _ l),agr _ (mem_union_left _ z)] at ez
      exact paired L l M m Z z eq ez
    apply ih (union_subset sub ins) (c := d') (by simpa only [union_assoc] using v') p' _ next
    intro a b
    exact (lower a b).trans (card_le_card (inter_subset_inter (colorsGrow inc agr a) (colorsGrow inc agr b)))

theorem plain_plan {Q : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 3) (few : (T Q).card ≤ 22)
    (xs : List (Fin 13)) (good : rowsOK (P Q) (fun _ _ => 0) ∅ xs = true) : EFL13Completion.Colorable Q := by
  classical
  have tri (L) (l : L ∈ T Q) : L.card = 3 := le_antisymm (rk _ (mem_filter.mp l).1) (mem_filter.mp l).2
  obtain ⟨p,proper,fib⟩ := triples_paired 11 (by decide) (T Q) (fun L l M m => g.linear L (mem_filter.mp l).1 M (mem_filter.mp m).1) tri few
  let c (L : EFL13Geometry.Line) := if l : L ∈ T Q then (p ⟨L,l⟩).val else 0
  have tagged (L) (l : L ∈ T Q) : c L = (p ⟨L,l⟩).val := dite_eq_left l
  have v : Valid (T Q) c := by
    refine ⟨fun L l => (tagged L l) ▸ (p ⟨L,l⟩).isLt.trans (by decide),?_⟩
    intro L l M m ne hit eq
    have gg := proper ⟨L,l⟩ ⟨M,m⟩ (fun e => ne (congrArg Subtype.val e))
      (Fin.ext ((tagged L l).symm.trans (eq.trans (tagged M m))))
    exact hit.ne_empty (disjoint_iff_inter_eq_empty.mp gg.2)
  apply rows_sound g rk _ xs (empty_subset _) (c := c) (by simpa using v) _ (fun _ _ => Nat.zero_le _) good
  intro L l M m Z z eq ez
  rcases fib ⟨L,l⟩ ⟨M,m⟩ ⟨Z,z⟩ (Fin.ext ((tagged L l).symm.trans (eq.trans (tagged M m))))
    (Fin.ext ((tagged L l).symm.trans (ez.trans (tagged Z z)))) with h | h | h <;>
    first | exact Or.inl (congrArg Subtype.val h) | exact Or.inr (Or.inl (congrArg Subtype.val h)) | exact Or.inr (Or.inr (congrArg Subtype.val h))
end EFLM36Star

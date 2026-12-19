module
public import EFL13.QuadHall.Split
@[expose] public section
namespace EFLQuadHall
open Finset EFL13Geometry EFL13M32Pairs EFLThreeFivesM25 LL EFLM34Overlap EFLM36Star

attribute [local instance 2500] Finset.decidableDforallFinset

def targetRows (P D : Family) (gain : Gain) (G : Family) : List (Fin 13) → Bool
  | [] => decide (D ⊆ G)
  | x :: xs =>
    let N := around (D \ G) x
    rowOK P G x N gain && targetRows P D gain (G ∪ rowFamily x N) xs

private theorem colorsGrow {F H : Family} {c d : EFL13Geometry.Line → Nat}
    (incl : F ⊆ H) (agree : ∀ L ∈ F, d L = c L) (x : Fin 13) : atColors F c x ⊆ atColors H d x := by
  intro k hk
  obtain ⟨L,lt,rfl⟩ := mem_image.mp hk
  obtain ⟨l,xl⟩ := mem_thru.mp lt
  exact mem_image.mpr ⟨L,mem_thru.mpr ⟨incl l,xl⟩,agree _ l⟩


theorem rows_target {Q : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 3) (gain : Gain)
    (xs : List (Fin 13)) {D R G : Family} (target : D ⊆ P Q) (sub : G ⊆ P Q) (fixed : R ⊆ G)
    {c : EFL13Geometry.Line → Nat} (valid : Valid (T Q ∪ G) c)
    (paired : PairFib (T Q) c) (lower : sharedLower (T Q ∪ G) c gain)
    (ok : targetRows (P Q) D gain G xs = true) :
    ∃ d, Valid (T Q ∪ (D ∪ R)) d ∧ ∀ L ∈ R, d L = c L := by
  induction xs generalizing G c with
  | nil =>
    have inside : T Q ∪ (D ∪ R) ⊆ T Q ∪ G := union_subset_union_right (union_subset (of_decide_eq_true ok : D ⊆ G) fixed)
    exact ⟨c,⟨fun L l => valid.1 L (inside l),fun L l M m => valid.2 L (inside l) M (inside m)⟩,fun _ _ => rfl⟩
  | cons x xs ih =>
    let N := around (D \ G) x
    let A := rowFamily x N
    obtain ⟨check,next⟩ := Bool.and_eq_true_iff.mp ok
    have row : ProofRow (P Q) G x N (gain x) := by
      intro U u
      exact (of_decide_eq_true check : ∀ V ∈ N.powerset, V.Nonempty → numerical (P Q) G x V (gain x)) U u
    have leaf (y) (h : y ∈ N) : y ≠ x ∧ spoke x y ∈ P Q ∧ spoke x y ∉ G := by
      obtain ⟨ne,e⟩ := (mem_filter.mp h).2
      exact ⟨ne,target (mem_sdiff.mp e).1,(mem_sdiff.mp e).2⟩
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

    have low' : sharedLower (T Q ∪ (G ∪ A)) d' gain := fun a b =>
      (lower a b).trans (card_le_card (inter_subset_inter (colorsGrow inc agr a) (colorsGrow inc agr b)))
    obtain ⟨d,vv,gg⟩ := ih (union_subset sub ins) (fixed.trans subset_union_left) (c := d')
      (by simpa only [union_assoc] using v') p' low' next
    exact ⟨d,vv,fun L l => (gg L l).trans (agr L (mem_union_right _ (fixed l)))⟩
end EFLQuadHall

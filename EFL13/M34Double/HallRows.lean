module
public import EFL13.M34Double.HallPairs
@[expose] public section

namespace EFL13M34Double
open Finset EFL13Geometry EFLThreeFivesM25 TutteLean
variable {T : Family}

def choices (c : T → Fin 13) (palette : Finset (Fin 13)) (M : Line)
    (ban : Fin 13 → Fin 13) (x : Fin 13) : Finset (Fin 13) :=
  palette.filter (fun v => v ∉ used c x ∧ (x ∈ M → ban x ≠ v))

private theorem count_loss (c : T → Fin 13) (tri : ∀ L ∈ T, L.card = 3)
    (lin : Linear T) (proper : ∀ a b, a ≠ b → c a = c b → (disj T).Adj a b)
    (few : ∀ a b e, c a = c b → c a = c e → a = b ∨ a = e ∨ b = e)
    (P : Finset (Fin 13)) (M : Line) (ban : Fin 13 → Fin 13)
    (inj : Set.InjOn ban (M : Set (Fin 13))) (S : Line) (s4 : 4 ≤ S.card) (s6 : S.card ≤ 6) :
    ∃ B A : Finset (Fin 13),
      B.card + A.card = (P \ S.biUnion (choices c P M ban)).card ∧ A.card ≤ M.card ∧
      (if S.card = 4 then 2 else if S.card = 5 then 4 else 6) * B.card +
      (if S.card = 4 then 1 else if S.card = 5 then 2 else 4) * A.card ≤ S.card.choose 2 := by
  classical
  let C := S.biUnion (choices c P M ban)
  let missing := P \ C
  let B := missing.filter (fun v => ∀ y ∈ S, v ∈ used c y)
  let A := missing \ B
  have bSub : B ⊆ missing := filter_subset _ _
  have split : B.card + A.card = missing.card := by
    change B.card + (missing \ B).card = missing.card
    rw [card_sdiff_of_subset bSub]
    have := card_le_card bSub
    omega
  have missing_subset : ∀ v ∈ missing, ∀ y ∈ S, v ∈ used c y ∨ y ∈ M ∧ ban y = v := by
    intro v vm y ys
    by_cases vu : v ∈ used c y
    · exact Or.inl vu
    · apply Or.inr
      by_contra hb
      exact (mem_sdiff.mp vm).2 (mem_biUnion.mpr ⟨y,ys,mem_filter.mpr ⟨(mem_sdiff.mp vm).1,vu,
        fun ym eq => hb ⟨ym,eq⟩⟩⟩)
  have ex (v : Fin 13) (va : v ∈ A) : ∃ y ∈ S, v ∉ used c y ∧ y ∈ M ∧ ban y = v := by
    obtain ⟨vm,vb⟩ := mem_sdiff.mp va
    have no : ¬ ∀ y ∈ S, v ∈ used c y := fun h => vb (mem_filter.mpr ⟨vm,h⟩)
    push Not at no
    obtain ⟨y,ys,ny⟩ := no
    exact ⟨y,ys,ny,(missing_subset v vm y ys).resolve_left ny⟩
  have cardA : A.card ≤ M.card := by
    apply (card_le_card (t := M.image ban) ?_).trans card_image_le
    intro v va
    obtain ⟨y,_,_,ym,eq⟩ := ex v va
    exact mem_image.mpr ⟨y,ym,eq⟩
  have before (v : Fin 13) (vb : v ∈ B) :
      (if S.card = 4 then 2 else if S.card = 5 then 4 else 6) ≤ (internal c S v).card := by
    have eq : S.filter (fun y => v ∈ used c y) = S := filter_true_of_mem (mem_filter.mp vb).2
    have b := cost_internal c tri proper few (S := S) (v := v) (k := S.card) (by omega) s6
      (by rw [eq])
    simpa [show S.card ≠ 3 by omega] using b
  have after (v : Fin 13) (va : v ∈ A) :
      (if S.card = 4 then 1 else if S.card = 5 then 2 else 4) ≤ (internal c S v).card := by
    obtain ⟨y,ys,_,ym,yv⟩ := ex v va
    have sub : S.erase y ⊆ S.filter (fun z => v ∈ used c z) := by
      intro z hz
      obtain ⟨zy,zs⟩ := mem_erase.mp hz
      refine mem_filter.mpr ⟨zs,?_⟩
      rcases missing_subset v (mem_sdiff.mp va).1 z zs with h | ⟨zm,zv⟩
      · exact h
      · exact (zy (inj zm ym (zv.trans yv.symm))).elim
    have m := card_le_card sub
    rw [card_erase_of_mem ys] at m
    have b := cost_internal c tri proper few (k := S.card-1) (by omega) (by omega) m
    interval_cases v' : S.card <;> simp_all
  have one := sum_le_sum before
  have other := sum_le_sum after
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] at one other
  have apart : Disjoint B A := disjoint_left.mpr fun _ vb va => (mem_sdiff.mp va).2 vb
  have together := sum_internal c lin S (B ∪ A)
  rw [sum_union apart] at together
  exact ⟨B,A,split,cardA,(Nat.add_le_add one other).trans together⟩

theorem parallel_hall (c : T → Fin 13) (tri : ∀ L ∈ T, L.card = 3)
    (lin : Linear T) (proper : ∀ a b, a ≠ b → c a = c b → (disj T).Adj a b)
    (few : ∀ a b e, c a = c b → c a = c e → a = b ∨ a = e ∨ b = e)
    (P : Finset (Fin 13)) {N M : Line} (ban : Fin 13 → Fin 13)
    (inj : Set.InjOn ban (M : Set (Fin 13))) (uc : ∀ y ∈ N, (used c y).card ≤ 5)
    (bounds : (N.card ≤ 5 ∧ M.card ≤ 4 ∧ 9 ≤ P.card) ∨ (N.card ≤ 6 ∧ 10 ≤ P.card)) :
    ∃ d : N → Fin 13, Function.Injective d ∧ ∀ y, d y ∈ choices c P M ban y.val := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective'
    (fun y : N => choices c P M ban y.val)).mp
  intro s
  let S := s.image Subtype.val
  have sz : S.card = s.card := card_image_of_injOn Subtype.val_injective.injOn
  have sub : S ⊆ N := by
    intro y ys
    obtain ⟨z,_,rfl⟩ := mem_image.mp ys
    exact z.property
  have incl : S.biUnion (choices c P M ban) = s.biUnion (fun y => choices c P M ban y.val) := by
    ext v
    simp [S,mem_biUnion]
  rw [← incl,← sz]
  let C := S.biUnion (choices c P M ban)
  have cSub : C ⊆ P := by
    intro v vc
    obtain ⟨_,_,h⟩ := mem_biUnion.mp vc
    exact (mem_filter.mp h).1
  have ns := card_le_card sub
  have s6 : S.card ≤ 6 := by rcases bounds with h | h <;> omega
  have p9 : 9 ≤ P.card := by rcases bounds with h | h <;> omega
  have lower (y : Fin 13) (ys : y ∈ S) : P.card - 6 ≤ (choices c P M ban y).card := by
    have cond : P \ (insert (ban y) (used c y)) ⊆ choices c P M ban y := by
      intro v hv
      have ⟨vp,vr⟩ := mem_sdiff.mp hv
      exact mem_filter.mpr ⟨vp,fun vu => vr (mem_insert_of_mem vu),
        fun _ eq => vr (mem_insert.mpr (Or.inl eq.symm))⟩
    have b := le_card_sdiff (insert (ban y) (used c y)) P
    have d := card_insert_le (ban y) (used c y)
    have u := uc y (sub ys)
    exact (show P.card - 6 ≤ _ by omega).trans (b.trans (card_le_card cond))
  by_cases small : S.card ≤ P.card - 6
  · rcases S.eq_empty_or_nonempty with h | ⟨y,ys⟩
    · simp [h]
    · exact small.trans ((lower y ys).trans (card_le_card (fun v hv => mem_biUnion.mpr ⟨y,ys,hv⟩)))
  have s4 : 4 ≤ S.card := by omega
  obtain ⟨B,A,loss,ac,capacity⟩ := count_loss c tri lin proper few P M ban inj S s4 s6
  change _ = (P \ C).card at loss
  rw [card_sdiff_of_subset cSub] at loss
  change S.card ≤ C.card
  have cc := card_le_card cSub
  rcases bounds with ⟨n5,m4,p9⟩ | ⟨n6,p10⟩
  · have s5 : S.card ≤ 5 := by omega
    interval_cases S.card <;> norm_num [show Nat.choose 4 2 = 6 by decide, show Nat.choose 5 2 = 10 by decide, show Nat.choose 6 2 = 15 by decide] at capacity <;> omega
  · interval_cases S.card <;> norm_num [show Nat.choose 4 2 = 6 by decide, show Nat.choose 5 2 = 10 by decide, show Nat.choose 6 2 = 15 by decide] at capacity <;> omega

end EFL13M34Double

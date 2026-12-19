module
public import EFL13.Rank5Local.Hot
@[expose] public section

namespace EFLRank5Local
open Finset

abbrev ExteriorLine := Finset (Fin 8)
abbrev ExteriorLines := Finset ExteriorLine
abbrev AnchorMark := ExteriorLine → Option (Fin 5)

def through (S : ExteriorLines) (x : Fin 8) : ExteriorLines := S.filter (x ∈ ·)

def incidenceAnchors (S : ExteriorLines) (anc : AnchorMark) (x : Fin 8) : Finset (Fin 5) :=
  univ.filter (fun a => ∃ M ∈ through S x, anc M = some a)

def incidenceOutside (S : ExteriorLines) (anc : AnchorMark) (x : Fin 8) : ℕ :=
  ((through S x).filter (fun M => anc M = none)).card

def incidenceR₂ (S : ExteriorLines) (anc : AnchorMark) (u v : Fin 8) (a : Fin 5) : ℕ :=
  (S.filter (fun M => (u ∈ M ∨ v ∈ M) ∧ anc M = some a)).card

theorem through_card_le (S : ExteriorLines)
    (size : ∀ M ∈ S, 2 ≤ M.card)
    (lin : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → (M ∩ N).card ≤ 1) (x : Fin 8) :
    (through S x).card ≤ 7 := by
  classical
  have choosePoint (M : ExteriorLine) (hm : M ∈ through S x) :
      ∃ y ∈ M, y ≠ x := by
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (size M (mem_filter.mp hm).1)
    by_cases ax : a = x
    · exact ⟨b,hb,by simpa [ax] using ab.symm⟩
    · exact ⟨a,ha,ax⟩
  let f (M : (through S x)) : Fin 8 := (choosePoint M M.property).choose
  have inj : Function.Injective f := by
    intro M N eq
    by_contra ne
    have ms := mem_filter.mp M.property
    have ns := mem_filter.mp N.property
    have mp := (choosePoint M M.property).choose_spec
    have np := (choosePoint N N.property).choose_spec
    change f M ∈ M.val ∧ f M ≠ x at mp
    change f N ∈ N.val ∧ f N ≠ x at np
    have bound := lin M ms.1 N ns.1 (fun h => ne (Subtype.ext h))
    have low := one_lt_card.mpr ⟨f M,mem_inter.mpr ⟨mp.1,eq.symm ▸ np.1⟩,
      x,mem_inter.mpr ⟨ms.2,ns.2⟩,mp.2⟩
    omega
  have sub : ((through S x).attach.image f) ⊆ (univ : Finset (Fin 8)).erase x := by
    intro y hy
    obtain ⟨M,_,rfl⟩ := mem_image.mp hy
    exact mem_erase.mpr ⟨(choosePoint M M.property).choose_spec.2,mem_univ _⟩
  have le := card_le_card sub
  rw [card_image_of_injective _ inj, card_attach, card_erase_of_mem (mem_univ _)] at le
  exact le

theorem incidence_degree (S : ExteriorLines) (anc : AnchorMark)
    (size : ∀ M ∈ S, 2 ≤ M.card)
    (lin : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → (M ∩ N).card ≤ 1) :
    ∀ x, (incidenceAnchors S anc x).card + incidenceOutside S anc x ≤ 7 := by
  intro x
  let tagged := (through S x).filter (fun M => anc M ≠ none)
  have incl : (incidenceAnchors S anc x).image some ⊆ tagged.image anc := by
    intro o ho
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ho
    obtain ⟨M,hm,hanc⟩ := (mem_filter.mp ha).2
    exact mem_image.mpr ⟨M,mem_filter.mpr ⟨hm,by simp [hanc]⟩,hanc⟩
  have le := (card_le_card incl).trans card_image_le
  rw [card_image_of_injective _ (Option.some_injective _)] at le
  have sum := card_filter_add_card_filter_not
    (s := through S x) (fun M => anc M = none)
  have deg := through_card_le S size lin x
  change incidenceOutside S anc x + tagged.card = _ at sum
  omega

theorem incidence_r₂_bound (S : ExteriorLines) (anc : AnchorMark)
    (same : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ a : Fin 5,
      anc M = some a → anc N = some a → Disjoint M N) :
    ∀ u v a, incidenceR₂ S anc u v a ≤
      (if a ∈ incidenceAnchors S anc u then 1 else 0) +
      (if a ∈ incidenceAnchors S anc v then 1 else 0) := by
  intro u v a
  let hit (x : Fin 8) := (through S x).filter (fun M => anc M = some a)
  have one (x : Fin 8) : (hit x).card ≤ (if a ∈ incidenceAnchors S anc x then 1 else 0) := by
    by_cases ha : a ∈ incidenceAnchors S anc x
    · simp only [ha, ite_true]
      apply card_le_one.mpr
      intro M hm N hn
      by_contra ne
      obtain ⟨hm,am⟩ := mem_filter.mp hm
      obtain ⟨hn,an⟩ := mem_filter.mp hn
      obtain ⟨ms,xm⟩ := mem_filter.mp hm
      obtain ⟨ns,xn⟩ := mem_filter.mp hn
      exact disjoint_left.mp (same M ms N ns ne a am an) xm xn
    · simp only [ha, ite_false]
      apply Nat.le_of_eq
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro M hm
      obtain ⟨hm,am⟩ := mem_filter.mp hm
      exact ha (mem_filter.mpr ⟨mem_univ _,M,hm,am⟩)
  have eq : S.filter (fun M => (u ∈ M ∨ v ∈ M) ∧ anc M = some a) = hit u ∪ hit v := by
    ext M
    simp only [hit,through,mem_filter,mem_union]
    aesop
  rw [incidenceR₂,eq]
  exact (card_union_le _ _).trans (Nat.add_le_add (one u) (one v))

theorem incidence_cold (S : ExteriorLines) (anc : AnchorMark)
    (size : ∀ M ∈ S, 2 ≤ M.card)
    (lin : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → (M ∩ N).card ≤ 1)
    (same : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ a : Fin 5,
      anc M = some a → anc N = some a → Disjoint M N)
    (u v : Fin 8) (distinct : u ≠ v)
    (least : ∀ x y, x ≠ y → (incidenceAnchors S anc u).card + (incidenceAnchors S anc v).card ≤
      (incidenceAnchors S anc x).card + (incidenceAnchors S anc y).card)
    (tie : ∀ x y, x ≠ y →
      (incidenceAnchors S anc u).card + (incidenceAnchors S anc v).card =
      (incidenceAnchors S anc x).card + (incidenceAnchors S anc y).card →
      (hot (incidenceAnchors S anc) (incidenceOutside S anc) (incidenceR₂ S anc) u v).card ≤
      (hot (incidenceAnchors S anc) (incidenceOutside S anc) (incidenceR₂ S anc) x y).card) :
    hot (incidenceAnchors S anc) (incidenceOutside S anc) (incidenceR₂ S anc) u v = ∅ ∧
      ∀ y, y ≠ u → y ≠ v → ∀ a, a ∉ incidenceAnchors S anc y →
        incidenceR₂ S anc u v a + incidenceOutside S anc y ≤ 7 := by
  have cold := no_hot (incidenceAnchors S anc) (incidenceOutside S anc) (incidenceR₂ S anc)
    (incidence_degree S anc size lin) (incidence_r₂_bound S anc same) u v distinct least tie
  refine ⟨cold, ?_⟩
  intro y yu yv a miss
  by_contra bad
  have hy : y ∈ hot (incidenceAnchors S anc) (incidenceOutside S anc) (incidenceR₂ S anc) u v := by
    simp only [hot, mem_filter, mem_univ, true_and]
    exact ⟨yu,yv,a,miss,by omega⟩
  simp [cold] at hy

section
private def exampleS : ExteriorLines := {{0, 1}, {2, 3}, {1, 2}}
private def exampleMark (M : ExteriorLine) : Option (Fin 5) :=
  if M = {1, 2} then none else some 4

-- A common incident line is counted once, while distinct lines with the
-- same anchor are counted separately.
example : incidenceR₂ exampleS exampleMark 0 1 4 = 1 ∧
    incidenceR₂ exampleS exampleMark 0 2 4 = 2 ∧
    incidenceOutside exampleS exampleMark 1 = 1 ∧
    incidenceAnchors exampleS exampleMark 1 = {4} := by decide
end

end EFLRank5Local
